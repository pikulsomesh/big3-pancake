import Shifts.Ladder
import Shifts.Blocks
import Mathlib.Data.ZMod.Basic

/-!
# Subgroups that meet most cosets

A weaker form of the condition in `Shifts.Ladder`. `H ≤ M` are subgroups of `G`, the elements of `S`
in `M` are in `H`, and `S` meets the cosets `H k` with `k` outside `M` only. If tours of the orbits of
`H` are known, `G` has tours too (`tour_of_parts`). The new ingredient is a cyclic order of the points
of a complete multipartite graph with parts of equal size (`exists_multipartite`).

`tour_of_normal` deals with a normal subgroup `N` all of whose elements act like elements of `S`.
-/

open Equiv

namespace Shifts

universe u v w

section parts

/-- A cyclic order of a finite set in which `b` follows `a`. -/
lemma exists_cycle {P : Type*} [Finite P] {a b : P} (h : a ≠ b) :
    ∃ γ : Perm P, γ a = b ∧ ∀ x y, γ.SameCycle x y := by
  classical
  have e : swap a b • a = b := swap_apply_left a b
  obtain ⟨γ, h1, h2⟩ := EdgeFull.of_subset (V := P) (S := (Set.univ : Set (Perm P))) (K := ⊤) trivial
    (fun _ _ => trivial) a (swap a b) trivial trivial (by rw [e]; exact h.symm)
  have hall : ∀ y, y ∈ MulAction.orbit (⊤ : Subgroup (Perm P)) a := fun y =>
    ⟨⟨swap a y, trivial⟩, swap_apply_left a y⟩
  exact ⟨γ, h2.trans e, fun x y => (h1.one x (hall x) y).1 (hall y)⟩

/-- **Complete multipartite graphs.** `π` divides a finite set `Q` into parts of equal size. If `a`
and `b` are in different parts, there is a cyclic order of `Q` in which `b` follows `a` and no two
consecutive points are in the same part. -/
theorem exists_multipartite {Q P : Type*} [Finite Q] (π : Q → P)
    (heq : ∀ a b : Q, Nat.card {q // π q = π a} = Nat.card {q // π q = π b}) {a b : Q}
    (hab : π a ≠ π b) :
    ∃ τ : Perm Q, τ a = b ∧ (∀ q, π (τ q) ≠ π q) ∧ ∀ q q', τ.SameCycle q q' := by
  classical
  let c := Nat.card {q // π q = π a}
  have hc : NeZero c := ⟨by
    have : Nonempty {q // π q = π a} := ⟨⟨a, rfl⟩⟩
    exact Nat.card_pos.ne'⟩
  -- coordinates: the part, and a number modulo `c`
  have hcard : ∀ p : Set.range π, Nonempty ({q // π q = p} ≃ ZMod c) := by
    rintro ⟨_, q, rfl⟩
    have h1 : Nat.card {q' // π q' = π q} = c := heq q a
    have h2 : Nat.card (ZMod c) = c := Nat.card_zmod c
    have h3 : Finite (ZMod c) := Nat.finite_of_card_ne_zero (by rw [h2]; exact hc.out)
    exact ⟨(Finite.equivFinOfCardEq h1).trans (Finite.equivFinOfCardEq h2).symm⟩
  choose e he using fun p => (hcard p).elim fun e => (⟨e, trivial⟩ : ∃ _ : {q // π q = p} ≃ ZMod c, True)
  let pa : Set.range π := ⟨π a, a, rfl⟩
  let pb : Set.range π := ⟨π b, b, rfl⟩
  have hpab : pa ≠ pb := fun h => hab (congrArg Subtype.val h)
  let z : Set.range π → ZMod c := fun p =>
    if p = pa then e pa ⟨a, rfl⟩ else if p = pb then e pb ⟨b, rfl⟩ else 0
  let E : Q ≃ Set.range π × ZMod c :=
    { toFun := fun q => (⟨π q, q, rfl⟩, e ⟨π q, q, rfl⟩ ⟨q, rfl⟩ - z ⟨π q, q, rfl⟩)
      invFun := fun x => ((e x.1).symm (x.2 + z x.1)).1
      left_inv := fun q => by simp
      right_inv := by
        rintro ⟨p, i⟩
        have h1 := ((e p).symm (i + z p)).2
        have h2 : (⟨π ((e p).symm (i + z p)).1, _, rfl⟩ : Set.range π) = p := Subtype.ext h1
        have h3 : ∀ (p' : Set.range π) (h : p' = p) (h' : π ((e p).symm (i + z p)).1 = p'),
            e p' ⟨((e p).symm (i + z p)).1, h'⟩ - z p' = i := by
          rintro p' rfl h'
          simp
        exact Prod.ext h2 (h3 _ h2 rfl) }
  have hE1 : ∀ q, ((E q).1 : P) = π q := fun q => rfl
  have hEa : E a = (pa, 0) := by
    refine Prod.ext rfl ?_
    show e pa ⟨a, rfl⟩ - z pa = 0
    simp only [z, ite_true, sub_self]
  have hEb : E b = (pb, 0) := by
    refine Prod.ext rfl ?_
    show e pb ⟨b, rfl⟩ - z pb = 0
    simp only [z, ite_eq_right hpab.symm, ite_true, sub_self]
  obtain ⟨γ, hγa, hγ⟩ := exists_cycle hpab
  -- go round the parts, and add one when coming back to the part of `a`
  let T : Perm (Set.range π × ZMod c) :=
    Equiv.prodShear γ fun p => if γ p = pa then Equiv.addRight 1 else Equiv.refl _
  have hT1 : ∀ p i, γ p = pa → T (p, i) = (pa, i + 1) := fun p i h => by
    simp [T, Equiv.prodShear, h]
  have hT2 : ∀ p i, γ p ≠ pa → T (p, i) = (γ p, i) := fun p i h => by
    simp [T, Equiv.prodShear, h]
  have go : ∀ (n : ℕ) p i, (γ ^ n) p = pa → p ≠ pa → T.SameCycle (p, i) (pa, i + 1) := by
    intro n
    induction n with
    | zero => intro p i h h'; exact absurd h h'
    | succ n ih =>
      intro p i h _
      rw [← Perm.sameCycle_apply_left]
      by_cases h2 : γ p = pa
      · rw [hT1 p i h2]
      · rw [hT2 p i h2]
        exact ih _ i (by rw [← h, pow_succ, Perm.mul_apply]) h2
  have go' : ∀ p i, p ≠ pa → T.SameCycle (p, i) (pa, i + 1) := by
    intro p i h
    obtain ⟨n, hn⟩ := (hγ p pa).exists_nat_pow_eq
    exact go n p i hn h
  have up : ∀ i, T.SameCycle (pa, i) (pa, i + 1) := by
    intro i
    rw [← Perm.sameCycle_apply_left, hT2 pa i (by rw [hγa]; exact hpab.symm), hγa]
    exact go' pb i hpab.symm
  have all0 : ∀ n : ℕ, T.SameCycle (pa, 0) (pa, (n : ZMod c)) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ]; exact ih.trans (up _)
  have all1 : ∀ x, T.SameCycle (pa, 0) x := by
    rintro ⟨p, i⟩
    by_cases h : p = pa
    · subst h
      have := all0 i.val
      rwa [ZMod.natCast_zmod_val] at this
    · have := all0 (i + 1).val
      rw [ZMod.natCast_zmod_val] at this
      exact this.trans (go' p i h).symm
  have hne : ∀ x, (T x).1 ≠ x.1 := by
    rintro ⟨p, i⟩ h
    have h1 : (T (p, i)).1 = γ p := rfl
    rw [h1] at h
    -- a fixed point of `γ` would be alone
    have h2 : ∀ q, q = p := fun q => by
      obtain ⟨j, hj⟩ := hγ p q
      rw [Function.IsFixedPt.perm_zpow h j] at hj
      exact hj.symm
    exact hpab ((h2 pa).trans (h2 pb).symm)
  let τ : Perm Q := (E.trans T).trans E.symm
  have hτ : ∀ q, E (τ q) = T (E q) := fun q => by simp [τ]
  refine ⟨τ, ?_, ?_, ?_⟩
  · apply E.injective
    rw [hτ, hEa, hT2 pa 0 (by rw [hγa]; exact hpab.symm), hγa, hEb]
  · intro q h
    apply hne (E q)
    apply Subtype.ext
    rw [← hτ, hE1, hE1]; exact h
  · have hpow : ∀ (n : ℕ) q, E ((τ ^ n) q) = (T ^ n) (E q) := by
      intro n
      induction n with
      | zero => intro q; rfl
      | succ n ih => intro q; rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply, ih, hτ]
    intro q q'
    have h1 : T.SameCycle (E q) (E q') := (all1 _).symm.trans (all1 _)
    have : Finite (Set.range π × ZMod c) := Finite.of_equiv Q E
    obtain ⟨n, hn⟩ := h1.exists_nat_pow_eq
    exact ⟨n, E.injective (by rw [zpow_natCast, hpow, hn])⟩

end parts

section cosets
variable {G : Type u} {V : Type v} [Group G] [MulAction G V] {S : Set G}

/-- A transitive action maps to the cosets of any subgroup that contains a point stabilizer. -/
lemma exists_map_cosets [MulAction.IsPretransitive G V] (y : V) (J : Subgroup G)
    (hJ : MulAction.stabilizer G y ≤ J) :
    ∃ q : V → G ⧸ J, (∀ g : G, q (g • y) = (g : G ⧸ J)) ∧ ∀ (g : G) v, q (g • v) = g • q v := by
  have h1 : ∀ v : V, ∃ g : G, g • y = v := fun v => MulAction.exists_smul_eq G y v
  choose f hf using h1
  have key : ∀ g : G, ((f (g • y) : G) : G ⧸ J) = (g : G ⧸ J) := by
    intro g
    rw [QuotientGroup.eq]
    apply hJ
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    exact (hf _).symm
  refine ⟨fun v => (f v : G ⧸ J), key, fun g v => ?_⟩
  obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq G y v
  show ((f (g • k • y) : G) : G ⧸ J) = g • ((f (k • y) : G) : G ⧸ J)
  rw [key, ← mul_smul, key]; rfl

/-- A tour carried over by a bijection that commutes with the action. -/
lemma tour_of_bijective {Q : Type w} [MulAction G Q] [Finite Q] (q : V → Q)
    (hq : ∀ (g : G) x, q (g • x) = g • q x) (hb : Function.Bijective q) {τ : Perm Q}
    (hτ : Tour S ⊤ (Set.univ : Set Q) τ) :
    ∃ σ : Perm V, Tour S ⊤ (Set.univ : Set V) σ ∧ ∀ x, q (σ x) = τ (q x) := by
  let E : V ≃ Q := Equiv.ofBijective q hb
  let σ : Perm V := (E.trans τ).trans E.symm
  have h1 : ∀ x, q (σ x) = τ (q x) := fun x => E.apply_symm_apply (τ (E x))
  have h2 : ∀ (n : ℕ) x, q ((σ ^ n) x) = (τ ^ n) (q x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply, ih, h1]
  refine ⟨σ, ⟨fun x hx => absurd trivial hx, fun x _ => ?_, fun x _ y => ⟨fun _ => ?_, fun _ => trivial⟩⟩, h1⟩
  · obtain ⟨s, hs, -, h⟩ := hτ.arc (q x) trivial
    exact ⟨s, hs, trivial, hb.1 (by rw [h1, h, hq])⟩
  · obtain ⟨n, hn⟩ := ((hτ.one (q x) trivial (q y)).1 trivial).exists_nat_pow_eq
    exact ⟨n, hb.1 (by rw [zpow_natCast, h2, hn])⟩

/-- **Theorem 4′.** `G` acts transitively on `V`, and `H ≤ M < G` where `H` is normal in `M`. Tours of
the orbits of `H` are known. Every element of `S ∩ M` is in `H` or fixes all points, and `S` meets every
coset `H k` with `k` outside `M`. Then `V` has a tour through any edge `x → r • x` with `r ∈ S ∩ H`. -/
theorem tour_of_parts [Finite V] [MulAction.IsPretransitive G V] (h1 : (1 : G) ∈ S)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) {H M : Subgroup G}
    (hHM : H ≤ M) (hM : M ≠ ⊤) (hnorm : ∀ m ∈ M, ∀ h ∈ H, m * h * m⁻¹ ∈ H)
    (hSM : ∀ s ∈ S, s ∈ M → s ∈ H ∨ ∀ v : V, s • v = v)
    (hgen : H ≤ Subgroup.closure (S ∩ H)) (hfull : EdgeFull S H V)
    (hcos : ∀ k, k ∉ M → ∃ s ∈ S, ∃ h ∈ H, s = h * k) {x : V} {r : G} (hr : r ∈ S) (hrH : r ∈ H)
    (hrx : r • x ≠ x) : ∃ σ : Perm V, Tour S ⊤ (Set.univ : Set V) σ ∧ σ x = r • x := by
  classical
  have horb : ∀ y : V, MulAction.orbit (⊤ : Subgroup G) y = Set.univ := by
    intro y
    ext z
    simp only [Set.mem_univ, iff_true]
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G y z
    exact ⟨⟨g, trivial⟩, rfl⟩
  by_cases hcase : ∀ y : V, ∃ l ∈ MulAction.stabilizer G y, l ∉ M
  · -- any two orbits of `H` are adjacent
    have := tour_of_adjacent (K := ⊤) h1 hS hconj le_top hgen hfull (x := x) (fun u _ v _ huv => by
      obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq G u v
      by_cases hk : k ∈ M
      · obtain ⟨l, hl, hlM⟩ := hcase u
        have hlu : l • u = u := hl
        obtain ⟨s, hs, h, hh, rfl⟩ := hcos (k * l) fun h => hlM (by
          have := M.mul_mem (M.inv_mem hk) h
          rwa [inv_mul_cancel_left] at this)
        exact ⟨_, hs, trivial, ⟨h, hh⟩, by rw [mul_smul, mul_smul, hlu]; rfl⟩
      · obtain ⟨s, hs, h, hh, rfl⟩ := hcos k hk
        exact ⟨_, hs, trivial, ⟨h, hh⟩, by rw [mul_smul]; rfl⟩) hr hrH hrx
    rwa [horb] at this
  push Not at hcase
  obtain ⟨y, hy⟩ := hcase
  have hy : MulAction.stabilizer G y ≤ M := hy
  -- the orbit `H y` is a block, and `J` is its stabilizer
  let J : Subgroup G :=
    { carrier := {g | g ∈ M ∧ ∃ h ∈ H, g • y = h • y}
      one_mem' := ⟨M.one_mem, 1, H.one_mem, rfl⟩
      mul_mem' := by
        rintro a b ⟨ha, h, hh, e1⟩ ⟨hb, h', hh', e2⟩
        refine ⟨M.mul_mem ha hb, a * h' * a⁻¹ * h, H.mul_mem (hnorm a ha h' hh') hh, ?_⟩
        rw [mul_smul, e2, mul_smul (a * h' * a⁻¹), ← e1]
        simp only [mul_smul, inv_smul_smul]
      inv_mem' := by
        rintro a ⟨ha, h, hh, e1⟩
        refine ⟨M.inv_mem ha, a⁻¹ * h⁻¹ * a, ?_, ?_⟩
        · have := hnorm a⁻¹ (M.inv_mem ha) h⁻¹ (H.inv_mem hh)
          rwa [inv_inv] at this
        · rw [inv_smul_eq_iff, mul_smul, mul_smul, smul_inv_smul, e1, inv_smul_smul] }
  have hJM : J ≤ M := fun g hg => hg.1
  have hHJ : H ≤ J := fun h hh => ⟨hHM hh, h, hh, rfl⟩
  have hyJ : MulAction.stabilizer G y ≤ J := fun g hg => ⟨hy hg, 1, H.one_mem, by
    rw [one_smul]; exact hg⟩
  obtain ⟨q, hq1, hq⟩ := exists_map_cosets y J hyJ
  let π : G ⧸ J → G ⧸ M := Subgroup.quotientMapOfLE hJM
  have hπ : ∀ g : G, π (g : G ⧸ J) = (g : G ⧸ M) := fun g => rfl
  have hπs : ∀ (g : G) a, π (g • a) = g • π a := by
    intro g a
    induction a using QuotientGroup.induction_on with | H k => rfl
  have : Finite (G ⧸ J) := Finite.of_surjective q fun a => by
    induction a using QuotientGroup.induction_on with | H k => exact ⟨k • y, hq1 k⟩
  -- two points of the quotient in different parts are adjacent
  have hstep : ∀ a b : G ⧸ J, π a ≠ π b → ∃ s ∈ S, b = s • a := by
    intro a b hab
    induction a using QuotientGroup.induction_on with | H k =>
    induction b using QuotientGroup.induction_on with | H l =>
    have h2 : l⁻¹ * k ∉ M := fun h => hab (by
      rw [hπ, hπ, eq_comm, QuotientGroup.eq]; exact h)
    obtain ⟨s, hs, h, hh, e⟩ := hcos _ h2
    refine ⟨(k * s * k⁻¹)⁻¹, hS _ (hconj k s hs), ?_⟩
    show (l : G ⧸ J) = (((k * s * k⁻¹)⁻¹ * k : G) : G ⧸ J)
    rw [QuotientGroup.eq, e]
    have : l⁻¹ * ((k * (h * (l⁻¹ * k)) * k⁻¹)⁻¹ * k) = h⁻¹ := by group
    rw [this]
    exact hHJ (H.inv_mem hh)
  have hsize : ∀ a b : G ⧸ J, Nat.card {q // π q = π a} = Nat.card {q // π q = π b} := by
    intro a b
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G a b
    refine Nat.card_congr ((MulAction.toPerm g : Perm (G ⧸ J)).subtypeEquiv fun c => ?_)
    show π c = π a ↔ π (g • c) = π (g • a)
    rw [hπs, hπs]
    exact (MulAction.injective g).eq_iff.symm
  have htour : ∀ a b : G ⧸ J, π a ≠ π b → ∃ τ : Perm (G ⧸ J), Tour S ⊤ Set.univ τ ∧ τ a = b := by
    intro a b hab
    obtain ⟨τ, t1, t2, t3⟩ := exists_multipartite π hsize hab
    refine ⟨τ, ⟨fun _ h => absurd trivial h, fun c _ => ?_, fun c _ d => ⟨fun _ => t3 c d,
      fun _ => trivial⟩⟩, t1⟩
    obtain ⟨s, hs, h⟩ := hstep c (τ c) (t2 c).symm
    exact ⟨s, hs, trivial, h⟩
  -- the fibre through `g • y` is `g H y`
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G y x
  have hfib : {v | q v = q (g • y)} = (fun v => g • v) '' MulAction.orbit H y := by
    ext v
    obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq G (g • y) v
    rw [← mul_smul]
    constructor
    · intro h
      have h : q ((k * g) • y) = q (g • y) := h
      rw [hq1, hq1, eq_comm, QuotientGroup.eq] at h
      obtain ⟨-, h', hh, e⟩ := h
      refine ⟨h' • y, ⟨⟨h', hh⟩, rfl⟩, ?_⟩
      show g • h' • y = _
      rw [← e, mul_smul, smul_inv_smul]
    · rintro ⟨_, ⟨⟨h', hh⟩, rfl⟩, e⟩
      have e : g • h' • y = (k * g) • y := e
      show q ((k * g) • y) = q (g • y)
      rw [← e, ← mul_smul, hq1, hq1, eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
      exact hHJ hh
  -- tours of the fibre
  have hfibt : ∀ t ∈ S, t ∈ H → t • y ≠ y → ∃ κ : Perm V, Tour S ⊤ {v | q v = q (g • y)} κ ∧
      κ (g • y) = g • t • y := by
    intro t ht htH hty
    obtain ⟨κ, k1, k2⟩ := hfull y t ht htH hty
    refine ⟨_, hfib ▸ (k1.mono (le_top (a := H))).conj hconj g, ?_⟩
    show g • κ (g⁻¹ • g • y) = _
    rw [inv_smul_smul, k2]
  have hrg : r • g • y = g • (g⁻¹ * r * g) • y := by simp only [mul_smul, smul_inv_smul]
  have hs : g⁻¹ * r * g ∈ S := by simpa using hconj g⁻¹ r hr
  have hinM : g⁻¹ * r * g ∈ M → g⁻¹ * r * g ∈ H := by
    intro h
    refine (hSM _ hs h).resolve_right fun h' => hrx ?_
    rw [hrg, h' y]
  by_cases hsame : q (r • g • y) = q (g • y)
  · -- the edge is inside a fibre
    have hsM : g⁻¹ * r * g ∈ M := by
      rw [← mul_smul, hq1, hq1, eq_comm, QuotientGroup.eq] at hsame
      have := hJM hsame
      rwa [← mul_assoc] at this
    obtain ⟨κ, k1, k2⟩ := hfibt _ hs (hinM hsM) fun h => hrx (by rw [hrg, h])
    rw [← hrg] at k2
    obtain ⟨k, hk⟩ : ∃ k, k ∉ M := by
      by_contra h
      push Not at h
      exact hM (top_unique fun k _ => h k)
    obtain ⟨τ, t1, t2⟩ := htour (q (r • g • y)) ((g * k : G) : G ⧸ J) (by
      rw [hsame, hq1, hπ, hπ]
      intro h
      rw [QuotientGroup.eq, inv_mul_cancel_left] at h
      exact hk h)
    obtain ⟨s, hs', -, hs''⟩ := t1.arc (q (r • g • y)) trivial
    obtain ⟨σ, s1, -, s3⟩ := lift_fiber_edge hS hconj q hq t1 (a := r • g • y) (κ₀ := κ)
      (by rw [hsame]; exact k1) (fun h => hrx (κ.injective (h.trans k2.symm))) hs' hs''
      (by
        rw [t2, hsame, hq1]
        intro h
        have := congrArg π h
        rw [hπ, hπ, eq_comm, QuotientGroup.eq, inv_mul_cancel_left] at this
        exact hk this)
    exact ⟨σ, s1, (s3 _ hsame.symm (fun h => hrx h.symm)).trans k2⟩
  · have hdiff : π (q (g • y)) ≠ π (q (r • g • y)) := by
      intro h
      apply hsame
      rw [← mul_smul, hq1, hq1, hπ, hπ, QuotientGroup.eq, ← mul_assoc] at h
      rw [← mul_smul, hq1, hq1, eq_comm, QuotientGroup.eq, ← mul_assoc]
      exact hHJ (hinM h)
    obtain ⟨τ, t1, t2⟩ := htour _ _ hdiff
    by_cases hmove : ∃ h ∈ H, h • y ≠ y
    · obtain ⟨t, ht, htH, hty⟩ := exists_move hgen hmove
      obtain ⟨κ, k1, k2⟩ := hfibt t ht htH hty
      obtain ⟨σ, s1, s2, -⟩ := lift_fiber_edge hS hconj q hq t1 (a := g • y) (κ₀ := κ) k1
        (by rw [k2]; exact fun h => hty (MulAction.injective g h)) hr (by rw [t2, hq])
        (by rw [t2]; exact hsame)
      exact ⟨σ, s1, s2⟩
    · push Not at hmove
      have hinj : Function.Injective q := fun u v huv => by
        obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq G y u
        obtain ⟨l, rfl⟩ := MulAction.exists_smul_eq G y v
        rw [hq1, hq1, QuotientGroup.eq] at huv
        obtain ⟨-, h, hh, e⟩ := huv
        rw [hmove h hh, mul_smul, inv_smul_eq_iff] at e
        exact e.symm
      obtain ⟨σ, s1, s2⟩ := tour_of_bijective q hq ⟨hinj, fun a => by
        induction a using QuotientGroup.induction_on with | H k => exact ⟨k • y, hq1 k⟩⟩ t1
      exact ⟨σ, s1, hinj ((s2 _).trans t2)⟩

end cosets

section normal
variable {G : Type u} {V : Type v} [Group G] [MulAction G V] {S : Set G}

/-- Every edge from `x` to `r • x` with `r ∈ S` is on a tour of all points. (For transitive actions.) -/
def AllEdges (S : Set G) (V : Type v) [MulAction G V] : Prop :=
  ∀ x : V, ∀ r ∈ S, r • x ≠ x → ∃ σ : Perm V, Tour S ⊤ (Set.univ : Set V) σ ∧ σ x = r • x

/-- **Lemma 4, a normal subgroup made of steps.** Every element of the normal subgroup `N` acts on `V` like an
element of `S ∩ N`. If all transitive actions in which `N` acts trivially are full, `V` is full. -/
theorem tour_of_normal [Finite V] [MulAction.IsPretransitive G V] (h1 : (1 : G) ∈ S)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) {N : Subgroup G} [N.Normal]
    (hN : ∀ n ∈ N, ∃ s ∈ S, s ∈ N ∧ ∀ v : V, n • v = s • v)
    (hq : ∀ (A : Type v) [MulAction G A] [Finite A] [MulAction.IsPretransitive G A],
      (∀ n ∈ N, ∀ a : A, n • a = a) → AllEdges S A) : AllEdges S V := by
  classical
  intro x r hr hrx
  by_cases htriv : ∀ n ∈ N, ∀ a : V, n • a = a
  · exact hq V htriv x r hr hrx
  push Not at htriv
  obtain ⟨n, hn, a, hna⟩ := htriv
  let _ : MulAction G (MulAction.orbitRel.Quotient N V) := quotientAction V N
  let q : V → MulAction.orbitRel.Quotient N V := fun v => Quotient.mk'' v
  have hqs : ∀ (g : G) v, q (g • v) = g • q v := fun g v => rfl
  have hqe : ∀ v w, q v = q w ↔ v ∈ MulAction.orbit N w := fun v w => Quotient.eq''
  have hsurj : Function.Surjective q := Quotient.mk''_surjective
  have : MulAction.IsPretransitive G (MulAction.orbitRel.Quotient N V) := ⟨fun b c => by
    obtain ⟨v, rfl⟩ := hsurj b
    obtain ⟨w, rfl⟩ := hsurj c
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G v w
    exact ⟨g, rfl⟩⟩
  have : Finite (MulAction.orbitRel.Quotient N V) := Finite.of_surjective q hsurj
  have hQ := hq (MulAction.orbitRel.Quotient N V) fun n hn b => by
    obtain ⟨v, rfl⟩ := hsurj b
    rw [← hqs, hqe]; exact ⟨⟨n, hn⟩, rfl⟩
  have hfib : {v | q v = q x} = MulAction.orbit N x := by ext v; exact hqe v x
  have hfull : EdgeFull S N V := .of_forall h1 hN
  by_cases hsame : q (r • x) = q x
  · -- the edge is inside an orbit of `N`
    obtain ⟨m, hm, e⟩ := exists_of_mem_orbit ((hqe _ _).1 hsame)
    obtain ⟨s, hs, hsN, h⟩ := hN m hm
    rw [h x] at e
    obtain ⟨κ, k1, k2⟩ := hfull x s hs hsN (by rw [← e]; exact hrx)
    rw [← hfib] at k1
    by_cases hone : ∀ s ∈ S, s • q x = q x
    · -- there is only one orbit
      have : {v | q v = q x} = Set.univ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x v
        have hle : Subgroup.closure S ≤ MulAction.stabilizer G (q x) :=
          (Subgroup.closure_le _).2 hone
        exact hle (hgen ▸ Subgroup.mem_top g)
      rw [this] at k1
      exact ⟨κ, k1.mono le_top, k2.trans e.symm⟩
    · push Not at hone
      obtain ⟨s₀, hs₀, hne⟩ := hone
      obtain ⟨τ, t1, t2⟩ := hQ (q x) s₀ hs₀ hne
      obtain ⟨σ, s1, -, s3⟩ := lift_fiber_edge hS hconj q hqs t1 (a := r • x) (κ₀ := κ)
        (by rw [hsame]; exact k1.mono le_top)
        (fun h => hrx (κ.injective (h.trans (e.trans k2.symm)))) hs₀ (by rw [hsame, t2])
        (by rw [hsame, t2]; exact hne)
      exact ⟨σ, s1, (s3 x hsame.symm fun h => hrx h.symm).trans (k2.trans e.symm)⟩
  · obtain ⟨τ, t1, t2⟩ := hQ (q x) r hr hsame
    -- `N` moves `x`
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G a x
    have hgn : g * n * g⁻¹ ∈ N := ‹N.Normal›.conj_mem n hn g
    obtain ⟨s, hs, hsN, h⟩ := hN _ hgn
    obtain ⟨κ, k1, k2⟩ := hfull (g • a) s hs hsN (by
      rw [← h]
      simp only [mul_smul, inv_smul_smul]
      exact fun h => hna (MulAction.injective g h))
    obtain ⟨σ, s1, s2, -⟩ := lift_fiber_edge hS hconj q hqs t1 (a := g • a) (κ₀ := κ)
      (by rw [hfib]; exact k1.mono le_top) (by
        rw [k2, ← h]
        simp only [mul_smul, inv_smul_smul]
        exact fun h => hna (MulAction.injective g h)) hr t2 (by rw [t2]; exact hsame)
    exact ⟨σ, s1, s2⟩

/-- Passing from an abstract group `G'` to its image in `G`. -/
lemma edgeFull_range {G' : Type w} [Group G'] (φ : G' →* G) [Finite V]
    (h : ∀ (A : Type v) [MulAction G' A] [Finite A] [MulAction.IsPretransitive G' A] (i : A → V),
      Function.Injective i → (∀ g a, i (g • a) = φ g • i a) → AllEdges (φ ⁻¹' S) A) :
    EdgeFull S φ.range V := by
  classical
  intro x r hr hrH hrx
  obtain ⟨r, rfl⟩ := hrH
  let A := MulAction.orbit φ.range x
  let _ : MulAction G' A := MulAction.compHom A φ.rangeRestrict
  have hi : ∀ (g : G') (a : A), ((g • a : A) : V) = φ g • (a : V) := fun g a => rfl
  have : MulAction.IsPretransitive G' A := ⟨by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hb' : b ∈ MulAction.orbit φ.range a := by rw [MulAction.orbit_eq_iff.2 ha]; exact hb
    obtain ⟨⟨_, g, rfl⟩, rfl⟩ := hb'
    exact ⟨g, Subtype.ext rfl⟩⟩
  obtain ⟨κ, k1, k2⟩ := h A (fun a => (a : V)) Subtype.val_injective hi
    ⟨x, MulAction.mem_orbit_self x⟩ r hr fun h => hrx (congrArg Subtype.val h)
  have e1 : ∀ x : A, Perm.ofSubtype κ (x : V) = κ x := fun x => Perm.ofSubtype_apply_coe κ x
  have e2 : ∀ (i : ℤ) (x : A), ((Perm.ofSubtype κ) ^ i) (x : V) = (κ ^ i) x :=
    fun i x => by rw [← map_zpow]; exact Perm.ofSubtype_apply_coe _ x
  refine ⟨Perm.ofSubtype κ, ⟨fun y hy => Perm.ofSubtype_apply_of_not_mem κ hy, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨t, h2, -, h3⟩ := k1.arc ⟨y, hy⟩ trivial
    exact ⟨φ t, h2, ⟨t, rfl⟩, by rw [e1 ⟨y, hy⟩, h3]; rfl⟩
  · intro y hy z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := (k1.one ⟨y, hy⟩ trivial ⟨z, hz⟩).1 trivial
      exact ⟨i, by rw [e2 i ⟨y, hy⟩, hi]⟩
    · rintro ⟨i, hi⟩
      rw [e2 i ⟨y, hy⟩] at hi
      rw [← hi]; exact ((κ ^ i) ⟨y, hy⟩).2
  · rw [e1 ⟨x, MulAction.mem_orbit_self x⟩, k2]; rfl

end normal

/-- From tours to Hamilton cycles, with a prescribed edge. -/
theorem AllEdges.cycle {G X : Type*} [Group G] [MulAction G X] [Fintype X] [DecidableEq X]
    [MulAction.IsPretransitive G X] {S : Set G} (hfull : AllEdges S X) (h3 : 3 ≤ Fintype.card X)
    {Γ : SimpleGraph X} (hadj : ∀ s ∈ S, ∀ x : X, s • x = x ∨ Γ.Adj x (s • x)) {r : G} (hr : r ∈ S)
    {x : X} (hrx : r • x ≠ x) : ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, r • x) ∈ p.edges := by
  refine EdgeFull.cycle (S := S) h3 (fun y t ht _ hty => ?_) hadj hr hrx
  have : MulAction.orbit (⊤ : Subgroup G) y = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true]
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G y z
    exact ⟨⟨g, trivial⟩, rfl⟩
  rw [this]; exact hfull y t ht hty

/-- If every edge is on a tour and the steps move some point of a transitive action, the graph is
Hamiltonian. -/
theorem AllEdges.isHamiltonian {G X : Type*} [Group G] [MulAction G X] [Fintype X] [DecidableEq X]
    [MulAction.IsPretransitive G X] {S : Set G} (hfull : AllEdges S X) (h3 : 3 ≤ Fintype.card X)
    {Γ : SimpleGraph X} (hadj : ∀ s ∈ S, ∀ x : X, s • x = x ∨ Γ.Adj x (s • x))
    (hmove : ∃ r ∈ S, ∃ x : X, r • x ≠ x) : Γ.IsHamiltonian := by
  obtain ⟨r, hr, x, hrx⟩ := hmove
  obtain ⟨p, hp, -⟩ := hfull.cycle h3 hadj hr hrx
  exact fun _ => ⟨x, p, hp⟩

end Shifts
