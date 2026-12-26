import HardCase.LoopGroup
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! Theorem J of `lovasz/ONE_CYCLE.md`: toggling the loop `(abac)ᵏ`. -/

namespace HardCase

open TheoremD hiding Good Good.const Good.connected

universe u

variable {G : Type u} [Group G] {a b c : G}

/-! ### The statement -/

/-- The edges of the closed walk `(a b a c)ᵏ` from `1`: it visits `tⁱ, tⁱa, tⁱab, tⁱaba, tⁱ⁺¹`,
where `t = abac`. -/
def loopEdges (a b c : G) : Set (Sym2 G) :=
  {e | ∃ i : ℕ, e = s(turn a b c ^ i, turn a b c ^ i * a) ∨
    e = s(turn a b c ^ i * a, turn a b c ^ i * a * b) ∨
    e = s(turn a b c ^ i * a * b, turn a b c ^ i * a * b * a) ∨
    e = s(turn a b c ^ i * a * b * a, turn a b c ^ (i + 1))}

/-- Toggle the loop in the 2-factor of all `b`- and `c`-edges: remove the edges of the 2-factor
that are on the loop, and add the other edges of the loop. -/
def toggled (a b c : G) : SimpleGraph G :=
  SimpleGraph.fromEdgeSet
    (symmDiff (SimpleGraph.mulCayley ({b, c} : Set G)).edgeSet (loopEdges a b c))

/-- The points (cosets of `D`) that the loop visits. -/
def loopPoints (a b c : G) (D : Subgroup G) : Set (G ⧸ D) :=
  {p | ∃ i : ℕ, p = (turn a b c ^ i : G) ∨ p = (turn a b c ^ i * a : G) ∨
    p = (turn a b c ^ i * a * b : G) ∨ p = (turn a b c ^ i * a * b * a : G)}

/-- The cycles (connected components) of the toggled 2-factor that meet the points of the
loop. -/
def loopCycles (a b c : G) (D : Subgroup G) : Set (toggled a b c).ConnectedComponent :=
  {C | ∃ g, (toggled a b c).connectedComponentMk g = C ∧ (g : G ⧸ D) ∈ loopPoints a b c D}

/-! ### The proof -/

lemma even_dihedral {χ : G →* ℤˣ} {x y : G} (hx : x * x = 1) (hy : y * y = 1) (cx : χ x = -1)
    (cy : χ y = -1) : Subgroup.closure {x, y} ⊓ χ.ker = Subgroup.zpowers (x * y) := by
  have cxy : χ (x * y) = 1 := by simp [cx, cy]
  ext g
  rw [Subgroup.mem_inf, MonoidHom.mem_ker, mem_dihedral hx hy, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨⟨n, rfl | rfl⟩, h⟩
    · exact ⟨n, rfl⟩
    · rw [map_mul, map_zpow, cxy, cy] at h
      exact absurd h (by simp)
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n, Or.inl rfl⟩, by rw [map_zpow, cxy, one_zpow]⟩

lemma arc_x {x y : G} (hx : x * x = 1) (hy : y * y = 1) {i j : ℕ} (h : i < j) :
    (x * y) ^ i * x = (x * y) ^ j * y * (x * y) ^ (j - 1 - i) := by
  have h1 := zpow_mul_right hx hy ((j - 1 - i : ℕ) : ℤ)
  rw [zpow_natCast] at h1
  rw [mul_assoc, h1, ← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add,
    show (j : ℤ) + -((j - 1 - i : ℕ) : ℤ) = i + 1 by omega, zpow_add_one, mul_assoc, mul_assoc,
    hy, mul_one]

lemma arc_y {x y : G} (hx : x * x = 1) (hy : y * y = 1) {i j : ℕ} (h : i < j) :
    (x * y) ^ i * y = (x * y) ^ j * y * (x * y) ^ (j - i) := by
  have h1 := zpow_mul_right hx hy ((j - i : ℕ) : ℤ)
  rw [zpow_natCast] at h1
  rw [mul_assoc, h1, ← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add,
    show (j : ℤ) + -((j - i : ℕ) : ℤ) = i by omega]

/-- `(xy)ʲy` is an involution. -/
lemma arc_sq {x y : G} (hx : x * x = 1) (hy : y * y = 1) (j : ℕ) :
    ((x * y) ^ j * y) * ((x * y) ^ j * y) = 1 := by
  have h1 := conj_zpow_right hx hy (j : ℤ)
  rw [zpow_natCast] at h1
  calc _ = (x * y) ^ j * (y * (x * y) ^ j * y) := by simp only [mul_assoc]
    _ = 1 := by rw [h1, zpow_neg, zpow_natCast, mul_inv_cancel]

namespace Par

variable {χ : G →* ℤˣ} (P : Par a b c χ)
include P

lemma mem_loopGroup' [Finite G] {g : G} : g ∈ loopGroup a b c ↔
    ∃ i : ℕ, g = turn a b c ^ i ∨ g = turn a b c ^ i * a * b * a := by
  have hz : ∀ n : ℤ, ∃ i : ℕ, turn a b c ^ n = turn a b c ^ i := by
    intro n
    obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers (x := turn a b c)).2
      (Subgroup.zpow_mem_zpowers _ n)
    exact ⟨i, hi.symm⟩
  rw [P.mem_loopGroup]
  constructor
  · rintro ⟨n, rfl | rfl⟩
    · obtain ⟨i, hi⟩ := hz n
      exact ⟨i, Or.inl hi⟩
    · obtain ⟨i, hi⟩ := hz (n - 1)
      refine ⟨i, Or.inr ?_⟩
      rw [← hi, zpow_sub_one]
      simp only [turn, mul_inv_rev, P.ia, P.ib, P.ic, mul_assoc, P.bb, P.I.a2, mul_one]
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨i, Or.inl (by simp)⟩
    · refine ⟨i + 1, Or.inr ?_⟩
      rw [zpow_add_one, zpow_natCast]
      simp only [turn, mul_assoc, P.I.c2, mul_one]

omit P in
lemma turn_succ (i : ℕ) : turn a b c ^ (i + 1) = turn a b c ^ i * a * b * a * c := by
  rw [pow_succ]; simp only [turn, mul_assoc]

/-- The edges of the loop, seen from one end. -/
lemma mem_loopEdges [Finite G] {g h : G} : s(g, h) ∈ loopEdges a b c ↔
    (h = g * a ∧ (g ∈ loopGroup a b c ∨ g * a ∈ loopGroup a b c)) ∨
    (h = g * b ∧ g * a ∈ loopGroup a b c) ∨ (h = g * c ∧ g ∈ loopGroup a b c) := by
  have e1 : ∀ i : ℕ, turn a b c ^ i ∈ loopGroup a b c := fun i =>
    P.mem_loopGroup'.2 ⟨i, Or.inl rfl⟩
  have e2 : ∀ i : ℕ, turn a b c ^ i * a * b * a ∈ loopGroup a b c := fun i =>
    P.mem_loopGroup'.2 ⟨i, Or.inr rfl⟩
  have haa : ∀ x : G, x * a * a = x := fun x => by rw [mul_assoc, P.I.a2, mul_one]
  have hbb : ∀ x : G, x * b * b = x := fun x => by rw [mul_assoc, P.I.b2, mul_one]
  have hcc : ∀ x : G, x * c * c = x := fun x => by rw [mul_assoc, P.I.c2, mul_one]
  constructor
  · rintro ⟨i, h | h | h | h⟩ <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, Or.inl (e1 i)⟩
    · exact Or.inl ⟨(haa _).symm, Or.inr (by rw [haa]; exact e1 i)⟩
    · exact Or.inr (Or.inl ⟨rfl, by rw [haa]; exact e1 i⟩)
    · exact Or.inr (Or.inl ⟨(hbb _).symm, e2 i⟩)
    · exact Or.inl ⟨rfl, Or.inr (e2 i)⟩
    · exact Or.inl ⟨(haa _).symm, Or.inl (e2 i)⟩
    · exact Or.inr (Or.inr ⟨Par.turn_succ i, e2 i⟩)
    · exact Or.inr (Or.inr ⟨by rw [Par.turn_succ, hcc], e1 (i + 1)⟩)
  · have key : ∀ x, x ∈ loopGroup a b c → s(x, x * a) ∈ loopEdges a b c := by
      intro x hx
      obtain ⟨i, rfl | rfl⟩ := P.mem_loopGroup'.1 hx
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inl (by rw [haa]; exact Sym2.eq_swap)))⟩
    rintro (⟨rfl, h | h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact key g h
    · have := key _ h
      rw [haa] at this
      rw [Sym2.eq_swap]; exact this
    · obtain ⟨i, h | h⟩ := P.mem_loopGroup'.1 h
      · refine ⟨i, Or.inr (Or.inl ?_)⟩
        rw [← h, haa]
      · refine ⟨i, Or.inr (Or.inl ?_)⟩
        have : g = turn a b c ^ i * a * b := by
          rw [← haa g, h, haa]
        rw [this, hbb]; exact Sym2.eq_swap
    · obtain ⟨n, h | h⟩ := P.mem_loopGroup.1 h
      · obtain ⟨i, hi⟩ := P.mem_loopGroup'.1 (Subgroup.mul_mem _ (show g ∈ loopGroup a b c from
          P.mem_loopGroup.2 ⟨n, Or.inl h⟩) (c_mem (a := a) (b := b)))
        rcases hi with hi | hi
        · exfalso
          have := congrArg χ hi
          rw [h, map_mul, map_zpow, map_pow, P.xt, P.xc] at this
          exact absurd this (by simp)
        · refine ⟨i, Or.inr (Or.inr (Or.inr ?_))⟩
          rw [Par.turn_succ, ← hi, hcc]; exact Sym2.eq_swap
      · obtain ⟨i, hi⟩ := P.mem_loopGroup'.1 (show g ∈ loopGroup a b c from
          P.mem_loopGroup.2 ⟨n, Or.inr h⟩)
        rcases hi with hi | hi
        · exfalso
          have := congrArg χ hi
          rw [h, map_mul, map_zpow, map_pow, P.xt, P.xc] at this
          exact absurd this (by simp)
        · refine ⟨i, Or.inr (Or.inr (Or.inr ?_))⟩
          rw [Par.turn_succ, ← hi]

end Par

open Classical in
/-- The colour of the edge that the toggled 2-factor leaves out. -/
noncomputable def loopCol (a b c : G) (g : G) : G :=
  if g ∈ loopGroup a b c then c else if g * a ∈ loopGroup a b c then b else a

/-- The setting of Theorem J: an even number of points. -/
structure Loop (a b c : G) (χ : G →* ℤˣ) : Prop extends Par a b c χ where
  even : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))

namespace Loop

variable {χ : G →* ℤˣ} [Finite G] (L : Loop a b c χ)
include L

lemma l1 {e d : G} (he : e ∈ loopGroup a b c) (hd : d ∈ Subgroup.closure {b, c}) :
    e * d * a ∉ loopGroup a b c := by
  intro h
  apply L.toPar.lemma1 L.even (Subgroup.mul_mem _ (Subgroup.inv_mem _ he) h)
  have : e⁻¹ * (e * d * a) * a = d := by
    simp only [mul_assoc, L.I.a2, mul_one, inv_mul_cancel_left]
  rwa [this]

lemma l2 {e d : G} (he : e ∈ loopGroup a b c) (hd : d ∈ Subgroup.closure {b, c}) :
    e * a * d ∉ loopGroup a b c := by
  intro h
  apply L.toPar.lemma1 L.even (Subgroup.mul_mem _ (Subgroup.inv_mem _ h) he)
  have : (e * a * d)⁻¹ * e * a = d⁻¹ := by
    simp only [mul_inv_rev, L.toPar.ia, mul_assoc, inv_mul_cancel_left, L.I.a2, mul_one]
  rw [this]; exact Subgroup.inv_mem _ hd

lemma la {e : G} (he : e ∈ loopGroup a b c) : e * a ∉ loopGroup a b c := by
  simpa using L.l1 he (Subgroup.one_mem _)

lemma valid : Valid a b c (loopCol a b c) := by
  have haa : ∀ x : G, x * a * a = x := fun x => by rw [mul_assoc, L.I.a2, mul_one]
  intro g
  by_cases h1 : g ∈ loopGroup a b c
  · have h2 : g * c ∈ loopGroup a b c := Subgroup.mul_mem _ h1 Par.c_mem
    simp [loopCol, h1, h2]
  by_cases h2 : g * a ∈ loopGroup a b c
  · have h3 : g * b * a ∈ loopGroup a b c := by
      have := Subgroup.mul_mem _ h2 (Par.s_mem (a := a) (b := b) (c := c))
      simpa only [mul_assoc, L.toPar.aa] using this
    have h4 : g * b ∉ loopGroup a b c := fun h => L.la h h3
    simp [loopCol, h1, h2, h3, h4]
  · simp [loopCol, h1, h2, haa]

/-- The toggled graph is the 2-factor that leaves out the colours `loopCol`. -/
lemma toggled_eq : toggled a b c = fac a b c (loopCol a b c) := by
  have hI := L.I
  ext g h
  rw [toggled, SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff, SimpleGraph.mem_edgeSet,
    L.toPar.mem_loopEdges]
  have hcay : (SimpleGraph.mulCayley ({b, c} : Set G)).Adj g h ↔ h = g * b ∨ h = g * c := by
    rw [SimpleGraph.mulCayley_adj']
    constructor
    · rintro ⟨-, s, rfl | rfl, h | h⟩
      · exact Or.inl h.symm
      · exact Or.inl (by rw [h, mul_assoc, hI.b2, mul_one])
      · exact Or.inr h.symm
      · exact Or.inr (by rw [h, mul_assoc, hI.c2, mul_one])
    · rintro (rfl | rfl)
      · exact ⟨by simpa using hI.b1, b, by simp, Or.inl rfl⟩
      · exact ⟨by simpa using hI.c1, c, by simp, Or.inl rfl⟩
  rw [hcay]
  have hfac : (fac a b c (loopCol a b c)).Adj g h ↔ ∃ s, (s = a ∨ s = b ∨ s = c) ∧ h = g * s ∧
      s ≠ loopCol a b c g := by
    constructor
    · intro h
      obtain ⟨s, h1, h2, h3, -⟩ := Invs.adj_iff h
      exact ⟨s, h1, h2, h3⟩
    · rintro ⟨s, h1, rfl, h3⟩
      exact hI.adj L.valid h1 g h3
  rw [hfac]
  have hab := hI.ab
  have hac := hI.ac
  have hbc := hI.bc
  have hla : g ∈ loopGroup a b c → g * a ∉ loopGroup a b c := L.la
  constructor
  · rintro ⟨⟨rfl | rfl, h2⟩ | ⟨h1, h2⟩, hne⟩
    · refine ⟨b, by simp, rfl, ?_⟩
      by_cases h3 : g ∈ loopGroup a b c
      · simpa [loopCol, h3] using hbc
      · by_cases h4 : g * a ∈ loopGroup a b c
        · exact absurd (Or.inr (Or.inl ⟨rfl, h4⟩)) h2
        · simpa [loopCol, h3, h4] using hab.symm
    · refine ⟨c, by simp, rfl, ?_⟩
      by_cases h3 : g ∈ loopGroup a b c
      · exact absurd (Or.inr (Or.inr ⟨rfl, h3⟩)) h2
      · by_cases h4 : g * a ∈ loopGroup a b c
        · simpa [loopCol, h3, h4] using hbc.symm
        · simpa [loopCol, h3, h4] using hac.symm
    · rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · refine ⟨a, by simp, rfl, ?_⟩
        by_cases h3 : g ∈ loopGroup a b c
        · simpa [loopCol, h3] using hac
        · have h4 := h1.resolve_left h3
          simpa [loopCol, h3, h4] using hab
      · exact absurd (Or.inl rfl) h2
      · exact absurd (Or.inr rfl) h2
  · rintro ⟨s, rfl | rfl | rfl, rfl, h⟩
    · refine ⟨Or.inr ⟨Or.inl ⟨rfl, ?_⟩, ?_⟩, by simpa using hI.a1⟩
      · by_contra hn
        rw [not_or] at hn
        simp [loopCol, hn.1, hn.2] at h
      · simp [hab, hac]
    · refine ⟨Or.inl ⟨Or.inl rfl, ?_⟩, by simpa using hI.b1⟩
      rintro (⟨h1, -⟩ | ⟨-, h1⟩ | ⟨h1, -⟩)
      · exact hab (mul_left_cancel h1).symm
      · have h3 : g ∉ loopGroup a s c := fun h3 => hla h3 h1
        simp [loopCol, h3, h1] at h
      · exact hbc (mul_left_cancel h1)
    · refine ⟨Or.inl ⟨Or.inr rfl, ?_⟩, by simpa using hI.c1⟩
      rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩)
      · exact hac (mul_left_cancel h1).symm
      · exact hbc (mul_left_cancel h1).symm
      · simp [loopCol, h1] at h

/-! ### The pieces of the toggled 2-factor -/

/-- The exponents `j`, `j'` of the statement: least with `(bc)ʲ` and `a(cb)^{j'}a` on the
loop. -/
structure Exps (a b c : G) (j j' : ℕ) : Prop where
  hj : IsLeast {n : ℕ | 1 ≤ n ∧ (b * c) ^ n ∈ Subgroup.zpowers (turn a b c)} j
  hj' : IsLeast {n : ℕ | 1 ≤ n ∧ a * (c * b) ^ n * a ∈ Subgroup.zpowers (turn a b c)} j'

/-- The other end of the piece that starts at `1`. -/
def rho (b c : G) (j : ℕ) : G := (b * c) ^ j * c

/-- The other end of the piece that starts at `a`, times `a`. -/
def sig (a b c : G) (j' : ℕ) : G := a * ((c * b) ^ j' * b) * a

omit [Finite G] L in
lemma bcD : b * c ∈ Subgroup.closure {b, c} :=
  Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
omit [Finite G] L in
lemma cbD : c * b ∈ Subgroup.closure {b, c} :=
  Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

omit [Finite G] in
lemma turn_le {g : G} (h : g ∈ Subgroup.zpowers (turn a b c)) : g ∈ loopGroup a b c := by
  rw [← L.toPar.even_loopGroup] at h; exact h.1

variable {j j' : ℕ} (X : Exps a b c j j')
include X

omit [Finite G] in
lemma rho_mem : rho b c j ∈ loopGroup a b c :=
  Subgroup.mul_mem _ (L.turn_le X.hj.1.2) Par.c_mem

omit [Finite G] X in
lemma sig_eq : sig a b c j' = a * (c * b) ^ j' * a * (a * b * a) := by
  simp only [sig, mul_assoc, L.toPar.aa]

omit [Finite G] in
lemma sig_mem : sig a b c j' ∈ loopGroup a b c := by
  rw [L.sig_eq]
  exact Subgroup.mul_mem _ (L.turn_le X.hj'.1.2) Par.s_mem

omit [Finite G] in
lemma notMem₁ {e : G} (he : e ∈ loopGroup a b c) {i : ℕ} (h0 : 0 < i) (hi : i < j) :
    e * (b * c) ^ i ∉ loopGroup a b c := by
  intro h
  have h1 := (Subgroup.mul_mem_cancel_left _ he).1 h
  have h2 : (b * c) ^ i ∈ loopGroup a b c ⊓ χ.ker :=
    ⟨h1, show χ _ = 1 by rw [map_pow, L.toPar.xbc, one_pow]⟩
  rw [L.toPar.even_loopGroup] at h2
  exact absurd (X.hj.2 ⟨h0, h2⟩) (by omega)

omit [Finite G] in
lemma notMem₂ {e : G} (he : e ∈ loopGroup a b c) {i : ℕ} (h0 : 0 < i) (hi : i < j') :
    e * a * (c * b) ^ i * a ∉ loopGroup a b c := by
  intro h
  have h1 : a * (c * b) ^ i * a ∈ loopGroup a b c := by
    rw [← Subgroup.mul_mem_cancel_left _ he]; simpa only [mul_assoc] using h
  have h2 : a * (c * b) ^ i * a ∈ loopGroup a b c ⊓ χ.ker := by
    refine ⟨h1, ?_⟩
    change χ _ = 1
    simp [L.xa, L.xb, L.xc]
  rw [L.toPar.even_loopGroup] at h2
  exact absurd (X.hj'.2 ⟨h0, h2⟩) (by omega)

omit [Finite G] X in
lemma step {g s : G} (hs : s = a ∨ s = b ∨ s = c) (h : s ≠ loopCol a b c g) [Finite G] :
    (fac a b c (loopCol a b c)).Reachable g (g * s) :=
  (L.I.adj L.valid hs g h).reachable

omit X in
lemma reach_a {e : G} (he : e ∈ loopGroup a b c) :
    (fac a b c (loopCol a b c)).Reachable e (e * a) :=
  L.step (by simp) (by simpa [loopCol, he] using L.I.ac)

/-- Along the first kind of piece. -/
lemma reach₁ {e : G} (he : e ∈ loopGroup a b c) {i : ℕ} (hi : i < j) :
    (fac a b c (loopCol a b c)).Reachable e (e * (b * c) ^ i) ∧
    (fac a b c (loopCol a b c)).Reachable e (e * (b * c) ^ i * b) := by
  have hb : ∀ i : ℕ, (fac a b c (loopCol a b c)).Reachable (e * (b * c) ^ i)
      (e * (b * c) ^ i * b) := fun i => by
    refine L.step (by simp) ?_
    have h1 := L.l1 he (Subgroup.pow_mem _ bcD i)
    by_cases h2 : e * (b * c) ^ i ∈ loopGroup a b c
    · simpa [loopCol, h2] using L.I.bc
    · simpa [loopCol, h2, h1] using L.I.ab.symm
  induction i with
  | zero => simpa using hb 0
  | succ i ih =>
    have h1 := (ih (by omega)).2
    have h2 : (fac a b c (loopCol a b c)).Reachable (e * (b * c) ^ i * b)
        (e * (b * c) ^ (i + 1)) := by
      have h3 : e * (b * c) ^ (i + 1) = e * (b * c) ^ i * b * c := by
        rw [pow_succ]; simp only [mul_assoc]
      rw [h3]
      refine L.step (by simp) ?_
      have h4 : e * (b * c) ^ i * b ∉ loopGroup a b c := fun h => by
        have h5 := Subgroup.mul_mem _ h (Par.c_mem (a := a) (b := b))
        rw [← h3] at h5
        exact L.notMem₁ X he (Nat.succ_pos i) hi h5
      have h5 : e * (b * c) ^ i * b * a ∉ loopGroup a b c := by
        have := L.l1 he (Subgroup.mul_mem _ (Subgroup.pow_mem _ bcD i)
          (Subgroup.subset_closure (by simp : b ∈ ({b, c} : Set G))))
        simpa only [mul_assoc] using this
      simpa [loopCol, h4, h5] using L.I.ac.symm
    exact ⟨h1.trans h2, (h1.trans h2).trans (hb _)⟩

/-- Along the second kind of piece. -/
lemma reach₂ {e : G} (he : e ∈ loopGroup a b c) {i : ℕ} (hi : i < j') :
    (fac a b c (loopCol a b c)).Reachable e (e * a * (c * b) ^ i) ∧
    (fac a b c (loopCol a b c)).Reachable e (e * a * (c * b) ^ i * c) := by
  have hc : ∀ i : ℕ, (fac a b c (loopCol a b c)).Reachable (e * a * (c * b) ^ i)
      (e * a * (c * b) ^ i * c) := fun i => by
    refine L.step (by simp) ?_
    have h1 := L.l2 he (Subgroup.pow_mem _ cbD i)
    by_cases h2 : e * a * (c * b) ^ i * a ∈ loopGroup a b c
    · simpa [loopCol, h1, h2] using L.I.bc.symm
    · simpa [loopCol, h1, h2] using L.I.ac.symm
  induction i with
  | zero =>
    have := L.reach_a he
    have h0 := hc 0
    rw [pow_zero, mul_one] at h0 ⊢
    exact ⟨this, this.trans h0⟩
  | succ i ih =>
    have h1 := (ih (by omega)).2
    have h2 : (fac a b c (loopCol a b c)).Reachable (e * a * (c * b) ^ i * c)
        (e * a * (c * b) ^ (i + 1)) := by
      have h3 : e * a * (c * b) ^ (i + 1) = e * a * (c * b) ^ i * c * b := by
        rw [pow_succ]; simp only [mul_assoc]
      rw [h3]
      refine L.step (by simp) ?_
      have h4 : e * a * (c * b) ^ i * c * a ∉ loopGroup a b c := fun h => by
        have h5 := Subgroup.mul_mem _ h (Par.s_mem (a := a) (b := b) (c := c))
        apply L.notMem₂ X he (Nat.succ_pos i) hi
        rw [h3]
        simpa only [mul_assoc, L.toPar.aa] using h5
      have h5 : e * a * (c * b) ^ i * c ∉ loopGroup a b c := by
        have := L.l2 he (Subgroup.mul_mem _ (Subgroup.pow_mem _ cbD i)
          (Subgroup.subset_closure (by simp : c ∈ ({b, c} : Set G))))
        simpa only [mul_assoc] using this
      simpa [loopCol, h4, h5] using L.I.ab.symm
    exact ⟨h1.trans h2, (h1.trans h2).trans (hc _)⟩

lemma reach_rho {e : G} (he : e ∈ loopGroup a b c) :
    (fac a b c (loopCol a b c)).Reachable e (e * rho b c j) := by
  have hj := X.hj.1.1
  have h := (L.reach₁ X he (show j - 1 < j by omega)).2
  have e1 : (b * c) ^ (j - 1) * b = rho b c j := by
    have := arc_x L.I.b2 L.I.c2 (show j - 1 < j by omega)
    rwa [show j - 1 - (j - 1) = 0 by omega, pow_zero, mul_one] at this
  rwa [mul_assoc, e1] at h

lemma reach_sig {e : G} (he : e ∈ loopGroup a b c) :
    (fac a b c (loopCol a b c)).Reachable e (e * sig a b c j') := by
  have hj := X.hj'.1.1
  have h := (L.reach₂ X he (show j' - 1 < j' by omega)).2
  have e1 : (c * b) ^ (j' - 1) * c = (c * b) ^ j' * b := by
    have := arc_x L.I.c2 L.I.b2 (show j' - 1 < j' by omega)
    rwa [show j' - 1 - (j' - 1) = 0 by omega, pow_zero, mul_one] at this
  have h2 := (L.reach_a (Subgroup.mul_mem _ he (L.sig_mem X))).symm
  have e2 : e * sig a b c j' * a = e * a * (c * b) ^ (j' - 1) * c := by
    rw [mul_assoc (e * a), e1]
    simp only [sig, mul_assoc, L.I.a2, mul_one]
  rw [e2] at h2
  exact h.trans h2

omit [Finite G] in
lemma closure_le : Subgroup.closure {rho b c j, sig a b c j'} ≤ loopGroup a b c := by
  rw [Subgroup.closure_le]
  rintro x (rfl | rfl)
  exacts [L.rho_mem X, L.sig_mem X]

omit [Finite G] X in
lemma rho_sq : rho b c j * rho b c j = 1 := arc_sq L.I.b2 L.I.c2 j

omit [Finite G] X in
lemma sig_sq : sig a b c j' * sig a b c j' = 1 := by
  have := arc_sq L.I.c2 L.I.b2 j'
  calc _ = a * (((c * b) ^ j' * b) * ((c * b) ^ j' * b)) * a := by
        simp only [sig, mul_assoc, L.toPar.aa]
    _ = 1 := by rw [this, mul_one, L.I.a2]

lemma reach_closure {e h : G} (he : e ∈ loopGroup a b c)
    (hh : h ∈ Subgroup.closure {rho b c j, sig a b c j'}) :
    (fac a b c (loopCol a b c)).Reachable e (e * h) := by
  have hs : ∀ y ∈ ({rho b c j, sig a b c j'} : Set G), y⁻¹ = y ∧ y ∈ loopGroup a b c ∧
      ∀ e ∈ loopGroup a b c, (fac a b c (loopCol a b c)).Reachable e (e * y) := by
    rintro y (rfl | rfl)
    · exact ⟨inv_eq_of_mul_eq_one_left L.rho_sq, L.rho_mem X, fun e he => L.reach_rho X he⟩
    · exact ⟨inv_eq_of_mul_eq_one_left L.sig_sq, L.sig_mem X, fun e he => L.reach_sig X he⟩
  have key : e * h ∈ loopGroup a b c ∧ (fac a b c (loopCol a b c)).Reachable e (e * h) := by
    induction hh using Subgroup.closure_induction_right with
    | one => rw [mul_one]; exact ⟨he, .refl _⟩
    | mul_right x _ y hy h =>
      rw [← mul_assoc]
      exact ⟨Subgroup.mul_mem _ h.1 (hs y hy).2.1, h.2.trans ((hs y hy).2.2 _ h.1)⟩
    | mul_inv_cancel x _ y hy h =>
      rw [(hs y hy).1, ← mul_assoc]
      exact ⟨Subgroup.mul_mem _ h.1 (hs y hy).2.1, h.2.trans ((hs y hy).2.2 _ h.1)⟩
  exact key.2

/-- What one cycle covers. -/
def piece (a b c : G) (j j' : ℕ) (x : G) : Set G :=
  {g | ∃ h ∈ Subgroup.closure {rho b c j, sig a b c j'},
    (∃ i < j, g = x * h * (b * c) ^ i) ∨ ∃ i < j', g = x * h * a * (c * b) ^ i}

lemma piece_closed {x : G} (hx : x ∈ loopGroup a b c) {u v : G} (hu : u ∈ piece a b c j j' x)
    (h : (fac a b c (loopCol a b c)).Adj u v) : v ∈ piece a b c j j' x := by
  have hj := X.hj.1.1
  have hj' := X.hj'.1.1
  have mr : rho b c j ∈ Subgroup.closure {rho b c j, sig a b c j'} :=
    Subgroup.subset_closure (by simp)
  have ms : sig a b c j' ∈ Subgroup.closure {rho b c j, sig a b c j'} :=
    Subgroup.subset_closure (by simp)
  obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff h
  obtain ⟨k, hk, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩⟩ := hu
  · have hxk := Subgroup.mul_mem _ hx (L.closure_le X hk)
    have h2 := L.l1 hxk (Subgroup.pow_mem _ bcD i)
    rcases hs with rfl | rfl | rfl
    · -- an `a`-edge: only at the end
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact ⟨k, hk, Or.inr ⟨0, hj', by simp⟩⟩
      · exact absurd (by simp [loopCol, h2, L.notMem₁ X hxk h0 hi]) h1
    · refine ⟨k * rho s c j, Subgroup.mul_mem _ hk mr, Or.inl ⟨j - 1 - i, by omega, ?_⟩⟩
      rw [mul_assoc _ _ s, arc_x L.I.b2 L.I.c2 hi]
      simp only [rho, mul_assoc]
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact absurd (by simp [loopCol, hxk]) h1
      · refine ⟨k * rho b s j, Subgroup.mul_mem _ hk mr, Or.inl ⟨j - i, by omega, ?_⟩⟩
        rw [mul_assoc _ _ s, arc_y L.I.b2 L.I.c2 hi]
        simp only [rho, mul_assoc]
  · have hxk := Subgroup.mul_mem _ hx (L.closure_le X hk)
    have h2 := L.l2 hxk (Subgroup.pow_mem _ cbD i)
    rcases hs with rfl | rfl | rfl
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact ⟨k, hk, Or.inl ⟨0, hj, by simp [mul_assoc, L.I.a2]⟩⟩
      · exact absurd (by simp [loopCol, h2, L.notMem₂ X hxk h0 hi]) h1
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · refine absurd ?_ h1
        have h3 : x * k * a ∉ loopGroup a s c := L.la hxk
        have h4 : x * k * a * a ∈ loopGroup a s c := by rwa [mul_assoc, L.I.a2, mul_one]
        simp [loopCol, h3, h4]
      · refine ⟨k * sig a s c j', Subgroup.mul_mem _ hk ms, Or.inr ⟨j' - i, by omega, ?_⟩⟩
        rw [mul_assoc _ _ s, arc_y L.I.c2 L.I.b2 hi]
        simp only [sig, mul_assoc, L.toPar.aa]
    · refine ⟨k * sig a b s j', Subgroup.mul_mem _ hk ms, Or.inr ⟨j' - 1 - i, by omega, ?_⟩⟩
      rw [mul_assoc _ _ s, arc_x L.I.c2 L.I.b2 hi]
      simp only [sig, mul_assoc, L.toPar.aa]

/-- Two elements of `E` are on one cycle if and only if they are in one coset of `⟨ρ, σ⟩`. -/
lemma reach_iff {x y : G} (hx : x ∈ loopGroup a b c) (hy : y ∈ loopGroup a b c) :
    (fac a b c (loopCol a b c)).Reachable x y ↔
      x⁻¹ * y ∈ Subgroup.closure {rho b c j, sig a b c j'} := by
  constructor
  · rintro ⟨w⟩
    have key : ∀ u v, (fac a b c (loopCol a b c)).Walk u v → u ∈ piece a b c j j' x →
        v ∈ piece a b c j j' x := by
      intro u v w
      induction w with
      | nil => exact id
      | cons h _ ih => exact fun hu => ih (L.piece_closed X hx hu h)
    have h1 := key x y w ⟨1, Subgroup.one_mem _, Or.inl ⟨0, X.hj.1.1, by simp⟩⟩
    obtain ⟨k, hk, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩⟩ := h1
    · have hxk := Subgroup.mul_mem _ hx (L.closure_le X hk)
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simpa using hk
      · exact absurd hy (L.notMem₁ X hxk h0 hi)
    · have hxk := Subgroup.mul_mem _ hx (L.closure_le X hk)
      exact absurd hy (L.l2 hxk (Subgroup.pow_mem _ cbD i))
  · intro h
    simpa using L.reach_closure X hx h

/-- Every element at a point of the loop is on a cycle with an element of `E`. -/
lemma exists_reach {g : G}
    (hg : (g : G ⧸ Subgroup.closure {b, c}) ∈ loopPoints a b c (Subgroup.closure {b, c})) :
    ∃ e ∈ loopGroup a b c, (fac a b c (loopCol a b c)).Reachable e g := by
  have hj := X.hj.1.1
  have hj' := X.hj'.1.1
  have hE : ∀ x y : G, x ∈ loopGroup a b c → y ∈ loopGroup a b c → x * y ∈ loopGroup a b c :=
    fun x y hx hy => Subgroup.mul_mem _ hx hy
  have k1 : ∀ e ∈ loopGroup a b c, ∀ n : ℤ,
      ∃ e' ∈ loopGroup a b c, (fac a b c (loopCol a b c)).Reachable e' (e * (b * c) ^ n) := by
    intro e he n
    have h0 : (0 : ℤ) < j := by exact_mod_cast hj
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n h0.ne')
    have h1 := Int.emod_lt_of_pos n h0
    refine ⟨e * ((b * c) ^ j) ^ (n / j), hE _ _ he (Subgroup.zpow_mem _ (L.turn_le X.hj.1.2) _), ?_⟩
    have h2 := (L.reach₁ X (hE _ _ he (Subgroup.zpow_mem _ (L.turn_le X.hj.1.2) (n / j)))
      (show r < j by omega)).1
    have h3 : (b * c) ^ n = ((b * c) ^ j) ^ (n / j) * (b * c) ^ r := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, ← hr, Int.mul_ediv_add_emod]
    rwa [h3, ← mul_assoc]
  have k2 : ∀ e ∈ loopGroup a b c, ∀ n : ℤ,
      ∃ e' ∈ loopGroup a b c, (fac a b c (loopCol a b c)).Reachable e' (e * a * (c * b) ^ n) := by
    intro e he n
    have h0 : (0 : ℤ) < j' := by exact_mod_cast hj'
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n h0.ne')
    have h1 := Int.emod_lt_of_pos n h0
    have h4 := hE _ _ he (Subgroup.zpow_mem _ (L.turn_le X.hj'.1.2) (n / j'))
    refine ⟨_, h4, ?_⟩
    have h2 := (L.reach₂ X h4 (show r < j' by omega)).1
    have h3 : (c * b) ^ n = ((c * b) ^ j') ^ (n / j') * (c * b) ^ r := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, ← hr, Int.mul_ediv_add_emod]
    have h5 : (a * (c * b) ^ j' * a) ^ (n / j') = a * ((c * b) ^ j') ^ (n / j') * a := by
      have := conj_zpow (a := a) (b := (c * b) ^ j') (i := n / j')
      rwa [L.toPar.ia] at this
    rw [h3]
    rw [h5] at h2 ⊢
    simpa only [mul_assoc, L.toPar.aa] using h2
  -- all elements at the points of `e` and `ea`
  have m1 : ∀ e ∈ loopGroup a b c, (g : G ⧸ Subgroup.closure {b, c}) = e →
      ∃ e ∈ loopGroup a b c, (fac a b c (loopCol a b c)).Reachable e g := by
    intro e he h
    obtain ⟨n, hn⟩ := (mem_dihedral L.I.b2 L.I.c2).1 (QuotientGroup.eq.1 h.symm)
    rcases hn with hn | hn
    · have := k1 e he n
      rwa [← hn, mul_inv_cancel_left] at this
    · have := k1 (e * c) (hE _ _ he Par.c_mem) (-n)
      rwa [mul_assoc, zpow_mul_right L.I.b2 L.I.c2, neg_neg, ← hn, mul_inv_cancel_left] at this
  have m2 : ∀ e ∈ loopGroup a b c, (g : G ⧸ Subgroup.closure {b, c}) = (e * a : G) →
      ∃ e ∈ loopGroup a b c, (fac a b c (loopCol a b c)).Reachable e g := by
    intro e he h
    have h1 := QuotientGroup.eq.1 h.symm
    rw [Set.pair_comm] at h1
    obtain ⟨n, hn⟩ := (mem_dihedral L.I.c2 L.I.b2).1 h1
    rcases hn with hn | hn
    · have := k2 e he n
      rwa [← hn, mul_inv_cancel_left] at this
    · have := k2 (e * (a * b * a)) (hE _ _ he Par.s_mem) (-n)
      have e1 : e * (a * b * a) * a * (c * b) ^ (-n) = e * a * (b * (c * b) ^ (-n)) := by
        simp only [mul_assoc, L.toPar.aa]
      rwa [e1, zpow_mul_right L.I.c2 L.I.b2, neg_neg, ← hn, mul_inv_cancel_left] at this
  obtain ⟨i, h | h | h | h⟩ := hg
  · exact m1 _ (L.toPar.mem_loopGroup'.2 ⟨i, Or.inl rfl⟩) h
  · exact m2 _ (L.toPar.mem_loopGroup'.2 ⟨i, Or.inl rfl⟩) h
  · rw [QuotientGroup.mk_mul_of_mem _ (Subgroup.subset_closure (by simp))] at h
    exact m2 _ (L.toPar.mem_loopGroup'.2 ⟨i, Or.inl rfl⟩) h
  · exact m1 _ (L.toPar.mem_loopGroup'.2 ⟨i, Or.inr rfl⟩) h

omit X in
/-- The points of the loop are the points of `E` and of `Ea`. -/
lemma mem_loopPoints {D : Subgroup G} (hb : b ∈ D) {p : G ⧸ D} : p ∈ loopPoints a b c D ↔
    ∃ e ∈ loopGroup a b c, p = (e : G) ∨ p = (e * a : G) := by
  constructor
  · rintro ⟨i, h | h | h | h⟩
    · exact ⟨_, L.toPar.mem_loopGroup'.2 ⟨i, Or.inl rfl⟩, Or.inl h⟩
    · exact ⟨_, L.toPar.mem_loopGroup'.2 ⟨i, Or.inl rfl⟩, Or.inr h⟩
    · rw [QuotientGroup.mk_mul_of_mem _ hb] at h
      exact ⟨_, L.toPar.mem_loopGroup'.2 ⟨i, Or.inl rfl⟩, Or.inr h⟩
    · exact ⟨_, L.toPar.mem_loopGroup'.2 ⟨i, Or.inr rfl⟩, Or.inl h⟩
  · rintro ⟨e, he, h⟩
    obtain ⟨i, rfl | rfl⟩ := L.toPar.mem_loopGroup'.1 he
    · exact ⟨i, h.imp id Or.inl⟩
    · refine ⟨i, h.elim (fun h => Or.inr (Or.inr (Or.inr h))) fun h => Or.inr (Or.inl ?_)⟩
      rw [h, mul_assoc _ a a, L.I.a2, mul_one, QuotientGroup.mk_mul_of_mem _ hb]

/-- The number of cycles is the number of cosets of `⟨ρ, σ⟩` in `E`. -/
lemma ncard_loopCycles : (loopCycles a b c (Subgroup.closure {b, c})).ncard =
    (Subgroup.closure {rho b c j, sig a b c j'}).relIndex (loopGroup a b c) := by
  rw [Subgroup.relIndex, Subgroup.index]
  let f : loopGroup a b c → (toggled a b c).ConnectedComponent :=
    fun e => (toggled a b c).connectedComponentMk e.1
  have hf : ∀ x y : loopGroup a b c, f x = f y ↔ x⁻¹ * y ∈
      (Subgroup.closure {rho b c j, sig a b c j'}).subgroupOf (loopGroup a b c) := by
    intro x y
    rw [Subgroup.mem_subgroupOf, SimpleGraph.ConnectedComponent.eq, L.toggled_eq,
      L.reach_iff X x.2 y.2]
    rfl
  let F : loopGroup a b c ⧸ (Subgroup.closure {rho b c j, sig a b c j'}).subgroupOf
      (loopGroup a b c) → (toggled a b c).ConnectedComponent :=
    Quotient.lift f fun x y h => (hf x y).2 (QuotientGroup.leftRel_apply.1 h)
  have hF : Function.Injective F := by
    intro x y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    exact fun h => QuotientGroup.eq.2 ((hf x y).1 h)
  have hr : Set.range F = loopCycles a b c (Subgroup.closure {b, c}) := by
    ext C
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨x.1, rfl, (L.mem_loopPoints (Subgroup.subset_closure (by simp))).2
        ⟨x.1, x.2, Or.inl rfl⟩⟩
    · rintro ⟨g, rfl, hg⟩
      obtain ⟨e, he, h⟩ := L.exists_reach X hg
      refine ⟨QuotientGroup.mk ⟨e, he⟩, ?_⟩
      change (toggled a b c).connectedComponentMk e = _
      rw [SimpleGraph.ConnectedComponent.eq, L.toggled_eq]
      exact h
  rw [← hr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hF]

/-- **The count.** -/
lemma ncard_eq_gcd {u u' : ℤ} (hu : turn a b c ^ u = (b * c) ^ j)
    (hu' : turn a b c ^ u' = a * (c * b) ^ j' * a) :
    (loopCycles a b c (Subgroup.closure {b, c})).ncard =
      Int.gcd (orderOf (turn a b c)) (1 + u' - u) := by
  rw [L.ncard_loopCycles X]
  set H := Subgroup.closure {rho b c j, sig a b c j'} with hH
  have cr : χ (rho b c j) = -1 := by simp [rho, L.xb, L.xc]
  have cs : χ (sig a b c j') = -1 := by simp [sig, L.xa, L.xb, L.xc]
  have h1 := Subgroup.relIndex_mul_card H (loopGroup a b c)
  rw [inf_eq_left.2 (L.closure_le X)] at h1
  rw [odd_sq cr (show rho b c j ∈ H from Subgroup.subset_closure (by simp)),
    even_dihedral L.rho_sq L.sig_sq cr cs, odd_sq L.xc (Par.c_mem (a := a) (b := b)),
    L.toPar.even_loopGroup, Nat.card_zpowers, Nat.card_zpowers] at h1
  have h2 : rho b c j * sig a b c j' = turn a b c ^ (u - u' - 1) := by
    have e1 : (c * turn a b c ^ u' * c) = turn a b c ^ (-u') := conj_zpow_right L.toPar.s2 L.I.c2 u'
    rw [L.sig_eq, ← hu', rho, ← hu]
    calc _ = turn a b c ^ u * (c * turn a b c ^ u' * c) * (c * (a * b * a)) := by
          simp only [mul_assoc, L.toPar.cc]
      _ = _ := by
          have e2 : c * (a * b * a) = (turn a b c) ^ (-1 : ℤ) := by
            simp only [turn, zpow_neg_one, mul_inv_rev, L.toPar.ia, L.toPar.ib, L.toPar.ic,
              mul_assoc]
          rw [e1, e2, ← zpow_add, ← zpow_add]
          rfl
  rw [h2, orderOf_zpow] at h1
  have h3 : Int.gcd (orderOf (turn a b c)) (1 + u' - u) =
      (orderOf (turn a b c)).gcd (u - u' - 1).natAbs := by
    rw [Int.gcd, Int.natAbs_natCast, show (1 + u' - u : ℤ) = -(u - u' - 1) by ring, Int.natAbs_neg]
  rw [h3]
  have hk := orderOf_pos (turn a b c)
  set k := orderOf (turn a b c)
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_left k (u - u' - 1).natAbs
  set d := k.gcd (u - u' - 1).natAbs with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hk
  have h4 : k / d = q := by
    conv_lhs => rw [hq]
    exact Nat.mul_div_cancel_left q hd0
  rw [h4] at h1
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; omega
    · exact h
  apply Nat.eq_of_mul_eq_mul_right hq0
  rw [← hq]
  have : 2 * (H.relIndex (loopGroup a b c) * q) = 2 * k := by rw [← h1]; ring
  omega

omit [Finite G] in
/-- If `|ac|` is odd, one cycle is left. -/
lemma gcd_eq_one (hl : Odd (orderOf (a * c))) {u u' : ℤ} (hu : turn a b c ^ u = (b * c) ^ j)
    (hu' : turn a b c ^ u' = a * (c * b) ^ j' * a) :
    Int.gcd (orderOf (turn a b c)) (1 + u' - u) = 1 := by
  have hcb : ∀ n : ℕ, (c * b) ^ n = ((b * c) ^ n)⁻¹ := fun n => by
    rw [← inv_pow, mul_inv_rev, L.toPar.ib, L.toPar.ic]
  have hiff : ∀ n : ℕ, a * (c * b) ^ n * a ∈ Subgroup.zpowers (turn a b c) ↔
      (b * c) ^ n ∈ Subgroup.zpowers (turn a b c) := by
    intro n
    have hz : (b * c) ^ n ∈ Subgroup.zpowers (b * c) := Subgroup.npow_mem_zpowers _ n
    constructor
    · intro h
      have h1 : a * (a * (c * b) ^ n * a) * a = ((b * c) ^ n)⁻¹ := by
        rw [← hcb]; simp only [mul_assoc, L.toPar.aa, L.I.a2, mul_one]
      have h2 := L.toPar.odd_mem hl h (by rw [h1]; exact Subgroup.inv_mem _ hz)
      have h3 := L.toPar.a_inv h h2
      rw [h1, inv_inj] at h3
      rw [h3]; exact h
    · intro h
      have h1 := L.toPar.a_inv ((Subgroup.zpowers _).inv_mem h) (Subgroup.inv_mem _ hz)
      rw [hcb, h1, inv_inv]; exact h
  have hjj : j' = j := by
    apply X.hj'.unique
    have : {n : ℕ | 1 ≤ n ∧ a * (c * b) ^ n * a ∈ Subgroup.zpowers (turn a b c)} =
        {n : ℕ | 1 ≤ n ∧ (b * c) ^ n ∈ Subgroup.zpowers (turn a b c)} := by
      ext n; simp only [Set.mem_ofPred_eq, hiff]
    rw [this]; exact X.hj
  have h1 : turn a b c ^ u' = turn a b c ^ u := by
    have hz : (b * c) ^ j ∈ Subgroup.zpowers (b * c) := Subgroup.npow_mem_zpowers _ j
    have h2 := L.toPar.a_inv ((Subgroup.zpowers _).inv_mem X.hj.1.2) (Subgroup.inv_mem _ hz)
    rw [hu', hu, hjj, hcb, h2, inv_inv]
  have h2 : (orderOf (turn a b c) : ℤ) ∣ u' - u := by
    rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, h1, mul_inv_cancel]
  obtain ⟨q, hq⟩ := h2
  rw [show (1 + u' - u : ℤ) = 1 + orderOf (turn a b c) * q by rw [← hq]; ring]
  simp

end Loop

end HardCase
