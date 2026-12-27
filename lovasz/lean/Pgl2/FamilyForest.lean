import Pgl2.FamilyFin

/-! What the check of a forest says: the lists of hexagons for the small primes. -/

namespace Pgl2

universe u

open TheoremD (Invs)
open HardCase PathTheorem LargeOdd
open scoped MatrixGroups
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {p : ℕ} [hp : Fact p.Prime]
variable {G : Type u} [Group G] {f : G →* PGL(2, ZMod p)} {a b c : G} {s : ZMod p}

omit hp in
lemma cd_inj {i j i' j' : ℕ} (hj : j ≤ p) (hj' : j' ≤ p) (h : cd p i j = cd p i' j') : i = i' ∧ j = j' := by
  unfold cd at h
  have h1 : (i * (p + 1) + j) / (p + 1) = (i' * (p + 1) + j') / (p + 1) := by rw [h]
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.mul_comm i',
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)] at h1
  simp only [add_zero] at h1
  subst h1
  exact ⟨rfl, by omega⟩

lemma testBit_two {W m n k : ℕ} :
    (W ||| 2 ^ m ||| 2 ^ n).testBit k = true ↔ W.testBit k = true ∨ k = m ∨ k = n := by
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, or_assoc, eq_comm (a := k)]

/-- the points whose numbers are in the set `W` -/
def In (g : ℕ × ℕ → G ⧸ Subgroup.closure ({b, c} : Set G)) (W : ℕ) :
    Set (G ⧸ Subgroup.closure ({b, c} : Set G)) :=
  {z | ∃ i j, (i, j) ∈ prs p ∧ W.testBit (cd p i j) = true ∧ g (i, j) = z}

/-- The hexagons of `S` join the points of `W`, and none of them is superfluous. -/
structure Grown (a : G) (g : ℕ × ℕ → G ⧸ Subgroup.closure ({b, c} : Set G))
    (Z : Set (G ⧸ Subgroup.closure ({b, c} : Set G))) (W : ℕ) (S : Finset G) : Prop where
  join : ∀ R, Glues a b Z S R → ∀ x ∈ In (p := p) g W, ∀ y ∈ In (p := p) g W, R x y
  mem : ∀ e ∈ S, ((e * a : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) ∈ In (p := p) g W
  card : (In (p := p) g W).ncard = 2 * S.card + Z.ncard

namespace Fam
variable (K : Fam f a b c s)
include K

lemma run_sound [Finite G] {M : ℕ} (hM : goodMask M p = true)
    {g : ℕ × ℕ → G ⧸ Subgroup.closure ({b, c} : Set G)}
    (g1 : ∀ i j, (i, j) ∈ prs p → On f b c (L p i) (L p j) (g (i, j))) (g2 : Set.InjOn g (prs p))
    (g3 : ∀ z, ∃ x ∈ prs p, g x = z) {Z : Set (G ⧸ Subgroup.closure ({b, c} : Set G))} (l : List ℕ) :
    ∀ (W : ℕ) (S : Finset G), run M p l W = true → Grown (p := p) a g Z W S →
      ∃ S' : Finset G, JoinsAll a b Z S' ∧ 2 * S'.card + Z.ncard = Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G)) := by
  induction l with
  | nil =>
    intro W S h H
    simp only [run, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
    have hall : ∀ z, z ∈ In (p := p) g W := by
      intro z
      obtain ⟨⟨i, j⟩, h1, h2⟩ := g3 z
      obtain ⟨hi, hj, hij⟩ := mem_prs.1 h1
      exact ⟨i, j, h1, (h i (by omega) j (by omega)).resolve_left hij, h2⟩
    refine ⟨S, fun R hR x y => H.join R hR x (hall x) y (hall y), ?_⟩
    rw [← H.card, show In (p := p) g W = Set.univ from Set.eq_univ_of_forall hall, Set.ncard_univ]
  | cons t l ih =>
    intro W S h H
    simp only [run, Bool.and_eq_true, Bool.not_eq_true'] at h
    set i := t / (p + 1) / (p + 1)
    set j := t / (p + 1) % (p + 1) with hj'
    set k := t % (p + 1) with hk'
    obtain ⟨⟨⟨⟨⟨hi, ho⟩, w1⟩, w2⟩, w3⟩, hr⟩ := h
    replace hi := Nat.le_of_ble_eq_true hi
    have hj : j ≤ p := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    have hk : k ≤ p := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    have O := orb_ori hM hi hj hk ho
    have n1 : bk (L p i) (L p j) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul O.ne)
    have n2 : bk (L p j) (L p k) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul O.ne)
    have n3 : bk (L p k) (L p i) ≠ 0 := right_ne_zero_of_mul O.ne
    have ij : i ≠ j := fun h => n1 (by rw [h, bk_self])
    have jk : j ≠ k := fun h => n2 (by rw [h, bk_self])
    have ki : k ≠ i := fun h => n3 (by rw [h, bk_self])
    have m1 : (i, j) ∈ prs p := mem_prs.2 ⟨hi, hj, ij⟩
    have m2 : (j, k) ∈ prs p := mem_prs.2 ⟨hj, hk, jk⟩
    have m3 : (k, i) ∈ prs p := mem_prs.2 ⟨hk, hi, ki⟩
    obtain ⟨e, e1, e2, e3⟩ := K.step (g1 _ _ m1) O
    replace e2 := K.on_uniq e2 (g1 _ _ m2)
    replace e3 := K.on_uniq e3 (g1 _ _ m3)
    have q2 : g (j, k) ∉ In (p := p) g W := by
      rintro ⟨i', j', h1, h2, h3⟩
      have := g2 h1 m2 h3
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2, w2] at h2; exact absurd h2 (by simp)
    have q3 : g (k, i) ∉ In (p := p) g W := by
      rintro ⟨i', j', h1, h2, h3⟩
      have := g2 h1 m3 h3
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2, w3] at h2; exact absurd h2 (by simp)
    have q1 : g (i, j) ∈ In (p := p) g W := ⟨i, j, m1, w1, rfl⟩
    have q23 : g (j, k) ≠ g (k, i) := fun h => by
      have := g2 m2 m3 h
      simp only [Prod.mk.injEq] at this
      exact jk this.1
    have hin : In (p := p) g (W ||| 2 ^ cd p j k ||| 2 ^ cd p k i) =
        insert (g (j, k)) (insert (g (k, i)) (In (p := p) g W)) := by
      ext z
      constructor
      · rintro ⟨i', j', h1, h2, h3⟩
        obtain ⟨hi', hj', -⟩ := mem_prs.1 h1
        rcases testBit_two.1 h2 with h2 | h2 | h2
        · exact Or.inr (Or.inr ⟨i', j', h1, h2, h3⟩)
        · obtain ⟨rfl, rfl⟩ := cd_inj hj' hk h2; exact Or.inl h3.symm
        · obtain ⟨rfl, rfl⟩ := cd_inj hj' hi h2; exact Or.inr (Or.inl h3.symm)
      · rintro (rfl | rfl | ⟨i', j', h1, h2, h3⟩)
        · exact ⟨j, k, m2, testBit_two.2 (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨k, i, m3, testBit_two.2 (Or.inr (Or.inr rfl)), rfl⟩
        · exact ⟨i', j', h1, testBit_two.2 (Or.inl h2), h3⟩
    have eS : e ∉ S := fun h => q2 (by rw [← e2]; exact H.mem e h)
    refine ih _ (insert e S) hr ⟨?_, ?_, ?_⟩
    · intro R hR
      have hR' : Glues a b Z S R := ⟨hR.1, fun x hx => hR.2 x (Finset.mem_insert_of_mem hx)⟩
      obtain ⟨r1, r2⟩ := hR.2 e (Finset.mem_insert_self _ _)
      rw [e1, e2] at r1
      rw [e1, e3] at r2
      have key : ∀ x ∈ In (p := p) g (W ||| 2 ^ cd p j k ||| 2 ^ cd p k i), R (g (i, j)) x := by
        rw [hin]
        rintro x (rfl | rfl | hx)
        · exact r1
        · exact r2
        · exact H.join R hR' _ q1 _ hx
      exact fun x hx y hy => R.trans (R.symm (key x hx)) (key y hy)
    · intro x hx
      rw [hin]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [e2]; exact Or.inl rfl
      · exact Or.inr (Or.inr (H.mem x hx))
    · have : Finite (G ⧸ Subgroup.closure ({b, c} : Set G)) := inferInstance
      rw [hin, Set.ncard_insert_of_notMem (by rintro (h | h); exacts [q23 h, q2 h]) (Set.toFinite _),
        Set.ncard_insert_of_notMem q3 (Set.toFinite _), H.card, Finset.card_insert_of_notMem eS]
      omega

/-- The number of the line of a vector. -/
lemma ln_spec {x z : ℕ} (h : ((x : ZMod p), (z : ZMod p)) ≠ 0) :
    ln p x z ≤ p ∧ ∃ l : ZMod p, l ≠ 0 ∧ ((x : ZMod p), (z : ZMod p)) = l • L p (ln p x z) := by
  unfold ln
  split_ifs with h1
  · have h2 : (z : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero h1)
    rw [h2] at h
    refine ⟨le_rfl, x, fun h3 => h (by rw [h3]; rfl), ?_⟩
    rw [L_top, h2]; exact Prod.ext (by simp) (by simp)
  · have h2 : (z : ZMod p) ≠ 0 := fun h => h1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 h))
    refine ⟨(Nat.mod_lt _ hp.out.pos).le, z, h2, ?_⟩
    rw [L_lt (Nat.mod_lt _ hp.out.pos), ZMod.natCast_mod]
    refine Prod.ext ?_ (by simp)
    have h3 : (z : ZMod p) * (z : ZMod p) ^ (p - 2) = 1 := by
      rw [← pow_succ', show p - 2 + 1 = p - 1 by have := hp.out.two_le; omega]
      exact ZMod.pow_card_sub_one_eq_one h2
    simp only [Prod.smul_fst, smul_eq_mul]; push_cast
    linear_combination -(x : ZMod p) * h3

/-- The number of the point of a matrix. -/
lemma code_spec [Finite G] {M : ℕ} (hM : goodMask M p = true)
    {g : ℕ × ℕ → G ⧸ Subgroup.closure ({b, c} : Set G)}
    (g1 : ∀ i j, (i, j) ∈ prs p → On f b c (L p i) (L p j) (g (i, j))) {h : G} {x y z t : ℕ}
    (hh : Mt f h x y z t) : ∃ i j, (i, j) ∈ prs p ∧ code M p x y z t = cd p i j ∧ g (i, j) = h := by
  have hd := hh.det
  have e : (((x * t + (p - y * z % p)) : ℕ) : ZMod p) = x * t - y * z := by
    rw [Nat.cast_add, Nat.cast_sub (Nat.mod_lt _ hp.out.pos).le, ZMod.natCast_mod]
    push_cast; simp; ring
  have n1 : ((x : ZMod p), (z : ZMod p)) ≠ 0 := fun h => hd (by
    simp only [Prod.mk_eq_zero] at h; rw [h.1, h.2]; ring)
  have n2 : ((y : ZMod p), (t : ZMod p)) ≠ 0 := fun h => hd (by
    simp only [Prod.mk_eq_zero] at h; rw [h.1, h.2]; ring)
  obtain ⟨i1, l, l0, hl⟩ := K.ln_spec n1
  obtain ⟨i2, k, k0, hk⟩ := K.ln_spec n2
  have hne : ln p x z ≠ ln p y t := by
    intro h
    rw [← h] at hk
    have : bk ((x : ZMod p), (z : ZMod p)) ((y : ZMod p), (t : ZMod p)) = 0 := by
      rw [hl, hk, bk_smul, bk_smul', bk_self]; simp
    apply hd
    simp only [bk] at this
    linear_combination this
  unfold code
  split_ifs with hc
  · refine ⟨_, _, mem_prs.2 ⟨i1, i2, hne⟩, rfl, ?_⟩
    have h1 := mask_sq hM hc
    rw [e] at h1
    have h2 : On f b c ((x : ZMod p), (z : ZMod p)) ((y : ZMod p), (t : ZMod p)) (h : G) :=
      ⟨h, rfl, 1, 1, by convert h1 using 1; simp [bk]; ring, by simpa using hh⟩
    exact K.on_uniq (g1 _ _ (mem_prs.2 ⟨i1, i2, hne⟩)) (h2.smul l0 k0 hl hk)
  · refine ⟨_, _, mem_prs.2 ⟨i2, i1, hne.symm⟩, rfl, ?_⟩
    obtain ⟨w, w0, h1 | h1⟩ := K.dich _ hd
    · exact absurd (mask_of_sq hM (by rw [e]; exact ⟨w, w0, h1⟩)) hc
    · have h2 : On f b c ((y : ZMod p), (t : ZMod p)) ((x : ZMod p), (z : ZMod p)) (h : G) :=
        ⟨h * b, QuotientGroup.mk_mul_of_mem _ (Subgroup.subset_closure (by simp)), 1, 1,
          ⟨w, w0, by simp only [bk]; linear_combination -h1⟩,
          (hh.mul K.mb).congr (by ring) (by ring) (by ring) (by ring)⟩
      exact K.on_uniq (g1 _ _ (mem_prs.2 ⟨i2, i1, hne.symm⟩)) (h2.smul k0 l0 hk hl)

lemma turn_Mt : Mt f (turn a b c) (-1) s (-1) 0 :=
  (((K.ma.mul K.mb).mul K.ma).mul K.mc).congr (by ring) (by ring) (by ring) (by ring)

lemma loop_spec [Finite G] {M : ℕ} (hM : goodMask M p = true)
    {g : ℕ × ℕ → G ⧸ Subgroup.closure ({b, c} : Set G)}
    (g1 : ∀ i j, (i, j) ∈ prs p → On f b c (L p i) (L p j) (g (i, j))) (g2 : Set.InjOn g (prs p))
    {s₀ : ℕ} (hs : s = s₀) (k : ℕ) :
    Mt f (turn a b c ^ k) (loop M p s₀ k).1.1 (loop M p s₀ k).1.2.1 (loop M p s₀ k).1.2.2.1 (loop M p s₀ k).1.2.2.2 ∧
    ∀ z, z ∈ In (p := p) g (loop M p s₀ k).2 ↔
      ∃ i < k, z = (turn a b c ^ i : G) ∨ z = (turn a b c ^ i * a : G) := by
  induction k with
  | zero =>
    refine ⟨by simpa [loop] using Mt.one f, fun z => ?_⟩
    simp [In, loop]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [loop]
    generalize loop M p s₀ k = r at h1 h2 ⊢
    obtain ⟨⟨x, y, z, t⟩, W⟩ := r
    simp only at h1 h2 ⊢
    have cp : ((p - 1 : ℕ) : ZMod p) = -1 := by rw [Nat.cast_sub hp.out.one_le]; simp
    refine ⟨?_, fun q => ?_⟩
    · rw [pow_succ]
      refine (h1.mul K.turn_Mt).congr ?_ ?_ ?_ ?_ <;> rw [ZMod.natCast_mod] <;> push_cast [cp, hs] <;> ring
    · obtain ⟨i1, j1, m1, c1, d1⟩ := K.code_spec hM g1 h1
      obtain ⟨i2, j2, m2, c2, d2⟩ := K.code_spec hM g1 (h := turn a b c ^ k * a) (x := x + y) (y := y * (p - 1))
        (z := z + t) (t := t * (p - 1)) ((h1.mul K.ma).congr (by push_cast; ring) (by push_cast [cp]; ring)
          (by push_cast; ring) (by push_cast [cp]; ring))
      rw [c1, c2]
      constructor
      · rintro ⟨i, j, m, hb, rfl⟩
        rcases testBit_two.1 hb with hb | hb | hb
        · obtain ⟨n, hn, h3⟩ := (h2 _).1 ⟨i, j, m, hb, rfl⟩
          exact ⟨n, by omega, h3⟩
        · obtain ⟨rfl, rfl⟩ := cd_inj (mem_prs.1 m).2.1 (mem_prs.1 m1).2.1 hb
          exact ⟨k, by omega, Or.inl d1⟩
        · obtain ⟨rfl, rfl⟩ := cd_inj (mem_prs.1 m).2.1 (mem_prs.1 m2).2.1 hb
          exact ⟨k, by omega, Or.inr d2⟩
      · rintro ⟨n, hn, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
        · obtain ⟨i, j, m, hb, h4⟩ := (h2 q).2 ⟨n, hn, h3⟩
          exact ⟨i, j, m, testBit_two.2 (Or.inl hb), h4⟩
        · rcases h3 with rfl | rfl
          · exact ⟨i1, j1, m1, testBit_two.2 (Or.inr (Or.inl rfl)), d1⟩
          · exact ⟨i2, j2, m2, testBit_two.2 (Or.inr (Or.inr rfl)), d2⟩

/-- The Hamilton cycle, if the check of the forest succeeds. -/
lemma hamilton_of_chk [Fintype G] [DecidableEq G] (hd : Dif (ZMod p)) {M : ℕ} (hM : goodMask M p = true)
    (hm : 3 ≤ orderOf s) {s₀ k : ℕ} (hs : s = s₀) {l : List ℕ} (h : chk M p s₀ k l = true) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := K.invs
  have o2 : ∀ x : G, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun x h h' =>
    orderOf_eq_prime (by rw [pow_two, h]) h'
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact hamilton_cycle_of_not_bipartite a b c (o2 _ I.a2 I.a1) (o2 _ I.b2 I.b1) (o2 _ I.c2 I.c1)
      I.ab I.ac I.bc K.gen K.ab3 hbip
  obtain ⟨h1, -⟩ := loop_points K.two f K.inj a b c (o2 _ I.a2 I.a1) (o2 _ I.b2 I.b1) (o2 _ I.c2 I.c1)
    I.ab I.ac I.bc K.gen K.ab3 hbip K.free (by rwa [K.order])
  refine cycle_of_forest a b c (o2 _ I.a2 I.a1) (o2 _ I.b2 I.b1) (o2 _ I.c2 I.c1)
    I.ab I.ac I.bc K.gen K.ab3 K.free (Or.inr h1) fun χ _ _ _ _ Z hZ _ _ => ?_
  obtain ⟨g, g1, g2, g3⟩ := K.exists_num hd
  obtain ⟨h2, h3⟩ := K.loop_spec hM g1 g2 hs k
  unfold chk at h
  generalize loop M p s₀ k = r at h h2 h3
  obtain ⟨⟨x, y, z, t⟩, W⟩ := r
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h h2 h3
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, x0⟩, k0⟩, hr⟩ := h
  replace k0 := Nat.le_of_ble_eq_true k0
  have tk : turn a b c ^ k = 1 := by
    have hx : (x : ZMod p) ≠ 0 := by
      intro h; exact h2.det (by rw [h]; ring)
    exact (h2.smul (p' := 1) (q' := 0) (r' := 0) (t' := 1) (inv_ne_zero hx) (by field_simp) (by simp) (by simp)
      (by field_simp)).eq K.inj (.one f)
  have hW : In (p := p) g W = (Z : Set (G ⧸ Subgroup.closure ({b, c} : Set G))) := by
    ext q
    have red : ∀ i, turn a b c ^ i = turn a b c ^ (i % k) := fun i => pow_eq_pow_mod i tk
    rw [h3, Finset.mem_coe, hZ]
    constructor
    · rintro ⟨i, -, h | h⟩
      · exact ⟨i, Or.inl h⟩
      · exact ⟨i, Or.inr (Or.inl h)⟩
    · have hb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
      have hc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
      rintro ⟨i, h | h | h | h⟩
      · exact ⟨i % k, Nat.mod_lt _ k0, Or.inl (by rw [h, red i])⟩
      · exact ⟨i % k, Nat.mod_lt _ k0, Or.inr (by rw [h, red i])⟩
      · exact ⟨i % k, Nat.mod_lt _ k0, Or.inr (by rw [h, QuotientGroup.mk_mul_of_mem _ hb, red i])⟩
      · refine ⟨(i + 1) % k, Nat.mod_lt _ k0, Or.inl ?_⟩
        rw [h, ← red, pow_succ, ← QuotientGroup.mk_mul_of_mem _ hc]
        simp only [turn, mul_assoc]
  obtain ⟨S, h4, h5⟩ := K.run_sound (Z := (Z : Set (G ⧸ Subgroup.closure ({b, c} : Set G)))) hM g1 g2 g3 l W ∅ hr
    ⟨fun R hR x hx y hy => hR.1 x (hW ▸ hx) y (hW ▸ hy), by simp, by rw [hW]; simp⟩
  exact ⟨S, h4, by rwa [Set.ncard_coe_finset] at h5⟩

lemma hamilton_of_table [Fintype G] [DecidableEq G] (hd : Dif (ZMod p)) {M : ℕ} (hM : goodMask M p = true)
    {m : ℕ} (hs : orderOf s = m) (hm : 3 ≤ m) {T : List (ℕ × ℕ × List ℕ)} (h : tableOk M p m T = true) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  simp only [tableOk, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne] at h
  have key : ∀ n : ℕ, s.val ^ n % p = 1 ↔ s ^ n = 1 := by
    intro n
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.out.one_lt
    have h2 := ZMod.natCast_eq_natCast_iff' (s.val ^ n) 1 p
    rw [h1] at h2
    rw [← h2]; push_cast; rw [ZMod.natCast_zmod_val]
  rcases h s.val (ZMod.val_lt s) with (h1 | ⟨d, hd1, hd2, hd3⟩) | ⟨e, -, h1, h2⟩
  · exact absurd ((key m).2 (hs ▸ pow_orderOf_eq_one s)) h1
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd2) (orderOf_dvd_of_pow_eq_one ((key d).1 hd3))
    omega
  · exact K.hamilton_of_chk hd hM (hs ▸ hm) (by rw [ZMod.natCast_zmod_val]) h2

end Fam
end Pgl2
