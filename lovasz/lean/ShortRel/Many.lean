import ShortRel.Arcs

/-! From the forest of the quotient to a Hamilton cycle, also when several cycles pass through the points
of the loop (`lovasz/SIX_POINTS.md`, section 5). -/

namespace ShortRel

open HardCase PathTheorem
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G}

lemma hex_left {n e g : G} : g ∈ hexagon a b (n * e) ↔ ∃ h ∈ hexagon a b e, g = n * h := by
  simp only [mem_hex]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨e, by simp, rfl⟩, ⟨e * b, by simp, by simp only [mul_assoc]⟩,
      ⟨e * a, by simp, by simp only [mul_assoc]⟩, ⟨e * a * b, by simp, by simp only [mul_assoc]⟩,
      ⟨e * b * a, by simp, by simp only [mul_assoc]⟩,
      ⟨e * b * a * b, by simp, by simp only [mul_assoc]⟩]
  · rintro ⟨h, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp [mul_assoc]

/-- The set `Z` of points above the loop, and the data that join the cycles there. -/
structure Many (a b c : G) (D N : Subgroup G) (r : ℕ) (s : ℕ → G)
    (Z : Finset (G ⧸ D)) (w : G) (J t : ℤ) (e₀ : G) : Prop where
  rpos : 0 < r
  memZ : ∀ g : G, (g : G ⧸ D) ∈ Z ↔
    ∃ k < r, ∃ n ∈ N, ∃ d ∈ D, g = n * start a s k * d
  gen : N = Subgroup.zpowers w
  turn : (Arcs.F a b c N r s).Reachable 1 (w ^ t)
  todd : Odd t
  cop : IsCoprime t J
  fix : ∀ (i : ℤ) (g : G), (((w ^ J) ^ i * g : G) : G ⧸ D) = g
  r1 : (Arcs.F a b c N r s).Reachable 1 e₀
  r2 : (Arcs.F a b c N r s).Reachable w (e₀ * a)
  hexa : ∀ g ∈ hexagon a b e₀, out a N r s g = a
  third : ((e₀ * b * a : G) : G ⧸ D) ∉ Z

theorem hamilton_of_many_classical [Fintype G] {N : Subgroup G} {r : ℕ} {s : ℕ → G} {m : ℕ}
    {χ : G →* ℤˣ} (A : Arcs a b c N r s m χ) {D : Subgroup G}
    (hD : D = Subgroup.closure {b, c}) {Z : Finset (G ⧸ D)} {w : G}
    {J t : ℤ} {e₀ : G} (M : Many a b c D N r s Z w J t e₀) {T : Finset G}
    (hT : JoinsAll a b (Z : Set (G ⧸ D)) T)
    (hTc : 2 * T.card + Z.card = Nat.card (G ⧸ D)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hbD : b ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have H : Hex a b D := ⟨A.I.a2, A.I.b2, A.braid, hbD⟩
  set F := Arcs.F a b c N r s with hF
  have hwN : ∀ i : ℤ, w ^ i ∈ N := fun i => by rw [M.gen]; exact Subgroup.zpow_mem_zpowers w i
  -- the cycles above the loop are numbered modulo `k`
  let K : AddSubgroup ℤ :=
    { carrier := {i | F.Reachable 1 (w ^ i)}
      zero_mem' := by simp
      add_mem' := fun {i j} hi hj => by
        have := A.reach_left (hwN i) hj
        rw [mul_one, ← zpow_add] at this
        exact SimpleGraph.Reachable.trans hi this
      neg_mem' := fun {i} hi => by
        have := A.reach_left (hwN (-i)) hi
        rw [mul_one, ← zpow_add, neg_add_cancel, zpow_zero] at this
        exact this.symm }
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ i : ℤ, F.Reachable 1 (w ^ i) ↔ (k : ℤ) ∣ i := by
    obtain ⟨k₀, hk₀⟩ := (AddSubgroup.isAddCyclic K).exists_zsmul_surjective
    refine ⟨(k₀ : ℤ).natAbs, fun i => ?_⟩
    rw [Int.natAbs_dvd]
    change i ∈ K ↔ _
    constructor
    · intro hi
      obtain ⟨z, hz⟩ := hk₀ ⟨i, hi⟩
      have := congrArg Subtype.val hz
      exact ⟨z, by rw [mul_comm]; simpa using this.symm⟩
    · rintro ⟨z, rfl⟩
      have := K.zsmul_mem k₀.2 z
      rwa [smul_eq_mul, mul_comm] at this
  have hkt : (k : ℤ) ∣ t := (hk t).1 M.turn
  have hkodd : k % 2 = 1 := by
    obtain ⟨x, hx⟩ := hkt
    have := M.todd
    rw [hx, Int.odd_mul] at this
    have := this.1
    rw [Int.odd_iff] at this; omega
  have hsolve : ∀ l : ℤ, ∃ i : ℤ, (k : ℤ) ∣ J * i - l := by
    intro l
    obtain ⟨x, y, hxy⟩ := M.cop
    refine ⟨y * l, ?_⟩
    have : J * (y * l) - l = t * (-(x * l)) := by linear_combination l * hxy
    rw [this]; exact hkt.mul_right _
  have hww : ∀ i j : ℤ, F.Reachable (w ^ i) (w ^ j) ↔ (k : ℤ) ∣ j - i := by
    intro i j
    rw [← hk]
    constructor
    · intro h
      have := A.reach_left (hwN (-i)) h
      rwa [← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, neg_add_eq_sub] at this
    · intro h
      have := A.reach_left (hwN i) h
      rwa [mul_one, ← zpow_add, add_sub_cancel] at this
  -- every vertex above `Z` has a number
  have hstart : ∀ l ≤ r, ∃ i : ℤ, F.Reachable (w ^ i) (start a s l) := by
    intro l
    induction l with
    | zero => exact fun _ => ⟨0, by simp [start]⟩
    | succ l ih =>
      intro hl
      obtain ⟨i, hi⟩ := ih (by omega)
      have h1 := A.step (k := l) (by omega)
      have hn := (A.pow_mem l m).2 dvd_rfl
      rw [M.gen] at hn
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hn
      rw [← hj] at h1
      have := A.reach_left (hwN (-j)) (hi.trans h1)
      rw [← zpow_add, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul] at this
      exact ⟨_, this⟩
  have hnum : ∀ g : G, (g : G ⧸ D) ∈ Z → ∃ i : ℤ, F.Reachable (w ^ i) g := by
    intro g hg
    obtain ⟨l, hl, n, hn, d, hd, rfl⟩ := (M.memZ g).1 hg
    obtain ⟨n', hn', h1⟩ := A.above hl (hD ▸ hd)
    obtain ⟨i, hi⟩ := hstart l hl.le
    have h2 := A.reach_left (N.mul_mem hn hn') hi
    have h3 := A.reach_left hn h1
    rw [← mul_assoc, ← mul_assoc] at h3
    have h4 := N.mul_mem (N.mul_mem hn hn') (hwN i)
    rw [M.gen] at h4
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h4
    exact ⟨j, by rw [hj]; exact h2.trans h3⟩
  let lab : G → ℤ := fun g => if h : ∃ i : ℤ, F.Reachable (w ^ i) g then h.choose % k else 0
  have hlab : ∀ (i : ℤ) (g : G), F.Reachable (w ^ i) g → lab g = i % k := by
    intro i g h
    have h1 : ∃ i : ℤ, F.Reachable (w ^ i) g := ⟨i, h⟩
    simp only [lab, h1, dite_true]
    exact (Int.ModEq.symm (Int.modEq_iff_dvd.2 ((hww _ _).1 (h.trans h1.choose_spec.symm)))).eq
  have hreach : ∀ g g' : G, (g : G ⧸ D) ∈ Z → F.Reachable g g' → lab g' = lab g := by
    intro g g' hg h
    obtain ⟨i, hi⟩ := hnum g hg
    rw [hlab i g hi, hlab i g' (hi.trans h)]
  have hsamelab : ∀ g g' : G, (g : G ⧸ D) ∈ Z → (g' : G ⧸ D) ∈ Z → lab g = lab g' →
      F.Reachable g g' := by
    intro g g' hg hg' h
    obtain ⟨i, hi⟩ := hnum g hg
    obtain ⟨j, hj⟩ := hnum g' hg'
    rw [hlab i g hi, hlab j g' hj] at h
    exact (hi.symm.trans ((hww i j).2 (Int.modEq_iff_dvd.1 h))).trans hj
  have hlabJ : ∀ (i : ℤ) (g : G), (g : G ⧸ D) ∈ Z → lab ((w ^ J) ^ i * g) = (lab g + J * i) % k := by
    intro i g hg
    obtain ⟨j, hj⟩ := hnum g hg
    rw [← zpow_mul]
    have := A.reach_left (hwN (J * i)) hj
    rw [← zpow_add] at this
    rw [hlab _ _ this, hlab _ _ hj, Int.emod_add_emod, add_comm]
  have hlt : ∀ g, 0 ≤ lab g ∧ lab g < k := by
    intro g
    have h0 : (0 : ℤ) < k := by omega
    by_cases h1 : ∃ i : ℤ, F.Reachable (w ^ i) g
    · simp only [lab, h1, dite_true]
      exact ⟨Int.emod_nonneg _ h0.ne', Int.emod_lt_of_pos _ h0⟩
    · simp only [lab, h1, dite_false]; exact ⟨le_rfl, h0⟩
  -- ends lie above `Z`
  have hendZ : ∀ g, (∃ l < r, IsEnd a N s l g) → (g : G ⧸ D) ∈ Z := by
    rintro g ⟨l, hl, n, hn, h⟩
    refine (M.memZ g).2 ⟨l, hl, n, hn, ?_⟩
    rcases h with h | h
    exacts [⟨1, Subgroup.one_mem _, by rw [h, mul_one]⟩, ⟨_, hD ▸ A.sD l, h⟩]
  have houta : ∀ g : G, ¬ ((g : G ⧸ D) ∈ Z ∧ ((g * a : G) : G ⧸ D) ∈ Z) → out a N r s g = a := by
    intro g h
    refine Arcs.out_a ?_
    rintro ⟨l, hl, he⟩
    exact h ⟨hendZ g ⟨l, hl, he⟩, hendZ _ (A.end_a hl he)⟩
  have hadj : ∀ u v, F.Adj u v → ((u : G ⧸ D) ∈ Z ∧ (v : G ⧸ D) ∈ Z) ∨ (u : G ⧸ D) = v := by
    intro u v h
    obtain ⟨y, hy, rfl, h1, -⟩ := Invs.adj_iff h
    rcases hy with rfl | rfl | rfl
    · left; by_contra h2; exact h1 (houta u h2).symm
    · right; exact (QuotientGroup.mk_mul_of_mem u hbD).symm
    · right; exact (QuotientGroup.mk_mul_of_mem u hcD).symm
  -- functions from a function on points and one on numbers
  let fn : (G ⧸ D → ℚ) → (ℤ → ℚ) → G → ℚ := fun f v g =>
    if (g : G ⧸ D) ∈ Z then v (lab g) else f (g : G ⧸ D)
  have hfn : ∀ f v x y, F.Adj x y → fn f v x = fn f v y := by
    intro f v x y h
    simp only [fn]
    by_cases hx : (x : G ⧸ D) ∈ Z
    · have hy : (y : G ⧸ D) ∈ Z := by
        rcases hadj x y h with h1 | h1
        exacts [h1.2, h1 ▸ hx]
      rw [ite_eq_left hx, ite_eq_left hy, hreach x y hx h.reachable]
    · have hxy : (x : G ⧸ D) = y := (hadj x y h).resolve_left fun h1 => hx h1.1
      rw [ite_eq_right hx, ite_eq_right (hxy ▸ hx), hxy]
  -- the forest: a function for each triple
  have h1Z : ((1 : G) : G ⧸ D) ∈ Z :=
    (M.memZ 1).2 ⟨0, M.rpos, 1, N.one_mem, 1, Subgroup.one_mem _, by simp [start]⟩
  have hfree : ∀ e ∈ T, ∃ f : G ⧸ D → ℚ, (∀ x ∈ Z, ∀ y ∈ Z, f x = f y) ∧
      (∀ e' ∈ T, e' ≠ e → f (e' : G) = f (e' * a : G) ∧ f (e' : G) = f (e' * b * a : G)) ∧
      f (e : G) ≠ f (e * a : G) ∧ f (e : G) ≠ f (e * b * a : G) ∧
      f (e * a : G) ≠ f (e * b * a : G) := by
    intro e he
    obtain ⟨f, hf1, hf2⟩ := hT.free ⟨_, h1Z⟩ hTc (fun e' => if e' = e then 1 else 0)
      (fun e' => if e' = e then 2 else 0)
    have h3 := hf2 e he
    simp only [ite_true] at h3
    refine ⟨f, hf1, fun e' he' hne => ?_, ?_, ?_, ?_⟩
    · have h4 := hf2 e' he'
      simp only [hne, ite_false] at h4
      exact ⟨(sub_eq_zero.1 h4.1).symm, (sub_eq_zero.1 h4.2).symm⟩
    all_goals intro h; linarith [h3.1, h3.2]
  have hsame : ∀ e ∈ T, ∀ u ∈ hexagon a b e, ∀ u' ∈ hexagon a b e, (u : G ⧸ D) ∈ Z →
      (u' : G ⧸ D) ∈ Z → u' = u ∨ u' = u * b := by
    intro e he u hu u' hu' hz hz'
    obtain ⟨f, hf1, -, h1, h2, h3⟩ := hfree e he
    have h := hf1 _ hz _ hz'
    rw [mem_hex] at hu hu'
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [H.pb] at h) <;>
      first
        | exact absurd h h1
        | exact absurd h h2
        | exact absurd h h3
        | exact absurd h.symm h1
        | exact absurd h.symm h2
        | exact absurd h.symm h3
        | simp [H.bb]
  have hTa : ∀ e ∈ T, ∀ g ∈ hexagon a b e, out a N r s g = a := by
    intro e he g hg
    refine houta g fun ⟨h1, h2⟩ => ?_
    rcases hsame e he g hg _ (hexagon_a H hg) h1 h2 with h | h
    · exact A.I.a1 (by simpa using h)
    · exact A.I.ab (mul_left_cancel h)
  -- move each triple of the forest to the cycle with number 0
  have hmove : ∀ e, ∃ i : ℤ, e ∈ T → ∀ g ∈ hexagon a b ((w ^ J) ^ i * e), (g : G ⧸ D) ∈ Z →
      lab g = 0 := by
    intro e
    by_cases he : e ∈ T
    swap
    · exact ⟨0, fun h => absurd h he⟩
    by_cases hz : ∃ g ∈ hexagon a b e, (g : G ⧸ D) ∈ Z
    swap
    · refine ⟨0, fun _ g hg h => absurd ⟨g, ?_, h⟩ hz⟩
      simpa using hg
    obtain ⟨g₀, hg₀, hz₀⟩ := hz
    obtain ⟨i, hi⟩ := hsolve (-lab g₀)
    refine ⟨i, fun _ g hg h => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hex_left.1 hg
    rw [M.fix] at h
    have h1 : lab u = lab g₀ := by
      rcases hsame e he g₀ hg₀ u hu hz₀ h with rfl | rfl
      · rfl
      · exact hreach _ _ hz₀ (A.edge (Or.inr (Or.inl rfl)) g₀ (by
          rw [hTa e he g₀ hg₀]; exact A.I.ab.symm))
    rw [hlabJ i u h, h1]
    exact Int.emod_eq_zero_of_dvd (by rwa [sub_neg_eq_add, add_comm] at hi)
  choose ν hν using hmove
  let τ : G → G := fun e => (w ^ J) ^ ν e * e
  -- the extra hexagons
  choose κ hκ using hsolve
  let ε : ℕ → G := fun q => (w ^ J) ^ κ (2 * q + 1) * e₀
  have he₀Z : (e₀ : G ⧸ D) ∈ Z ∧ ((e₀ * a : G) : G ⧸ D) ∈ Z := by
    have key : ∀ u v, F.Reachable u v → (u : G ⧸ D) ∈ Z → (v : G ⧸ D) ∈ Z := by
      rintro u v ⟨p⟩ hu
      induction p with
      | nil => exact hu
      | cons h _ ih =>
        rcases hadj _ _ h with h1 | h1
        exacts [ih h1.2, ih (h1 ▸ hu)]
    refine ⟨key _ _ M.r1 h1Z, key _ _ M.r2 ((M.memZ w).2 ⟨0, M.rpos, w, ?_, 1, Subgroup.one_mem _,
      by simp [start]⟩)⟩
    simpa using hwN 1
  have hεp : ∀ q (x : G), ((ε q * x : G) : G ⧸ D) = (e₀ * x : G) := fun q x => by
    simp only [ε, mul_assoc]; exact M.fix _ _
  have hεp' : ∀ q, ((ε q : G) : G ⧸ D) = (e₀ : G) := fun q => M.fix _ _
  have hε1 : ∀ q, 2 * q + 2 < k → lab (ε q) = 2 * q + 1 ∧ lab (ε q * a) = 2 * q + 2 := by
    intro q hq
    have h0 := hκ (2 * q + 1)
    have l0 : lab e₀ = 0 := by rw [hlab 0 e₀ (by rw [zpow_zero]; exact M.r1)]; simp
    have l1 : lab (e₀ * a) = 1 := by
      rw [hlab 1 (e₀ * a) (by rw [zpow_one]; exact M.r2)]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hm1 : (J * κ (2 * q + 1)) % k = (2 * q + 1) % k :=
      (Int.modEq_iff_dvd.2 (by rw [← neg_sub]; exact (dvd_neg.2 h0))).eq
    constructor
    · simp only [ε]
      rw [hlabJ _ _ he₀Z.1, l0, zero_add, hm1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · simp only [ε]
      rw [mul_assoc, hlabJ _ _ he₀Z.2, l1, ← Int.add_emod_emod, hm1, Int.add_emod_emod]
      rw [show (1 + (2 * (q : ℤ) + 1)) = 2 * q + 2 by ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  let X : Finset G := (Finset.range ((k - 1) / 2)).image ε
  have hX : ∀ e ∈ X, ∃ q, 2 * q + 2 < k ∧ e = ε q := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
    exact ⟨q, by have := Finset.mem_range.1 hq; omega, rfl⟩
  -- values of the functions
  have hτv : ∀ (f : G ⧸ D → ℚ) (v : ℤ → ℚ), (∀ z ∈ Z, f z = v 0) → ∀ e ∈ T, ∀ g ∈ hexagon a b e,
      fn f v ((w ^ J) ^ ν e * g) = f (g : G ⧸ D) := by
    intro f v hv e he g hg
    simp only [fn, M.fix]
    by_cases hz : (g : G ⧸ D) ∈ Z
    · rw [ite_eq_left hz, hν e he _ (hex_left.2 ⟨g, hg, rfl⟩) (by rw [M.fix]; exact hz), hv _ hz]
    · rw [ite_eq_right hz]
  have hτ : ∀ (f : G ⧸ D → ℚ) (v : ℤ → ℚ), (∀ z ∈ Z, f z = v 0) → ∀ e ∈ T,
      fn f v (τ e) = f (e : G) ∧ fn f v (τ e * a) = f (e * a : G) ∧
        fn f v (τ e * b * a) = f (e * b * a : G) := by
    intro f v hv e he
    refine ⟨hτv f v hv e he e (mem_hex.2 (by simp)), ?_, ?_⟩
    · have := hτv f v hv e he (e * a) (mem_hex.2 (by simp))
      rwa [← mul_assoc] at this
    · have := hτv f v hv e he (e * b * a) (mem_hex.2 (by simp))
      rwa [← mul_assoc, ← mul_assoc] at this
  have hεv : ∀ (f : G ⧸ D → ℚ) (v : ℤ → ℚ) (q : ℕ), 2 * q + 2 < k →
      fn f v (ε q) = v (2 * q + 1) ∧ fn f v (ε q * a) = v (2 * q + 2) ∧
        fn f v (ε q * b * a) = f (e₀ * b * a : G) := by
    intro f v q hq
    obtain ⟨h1, h2⟩ := hε1 q hq
    have h3 : ((ε q * b * a : G) : G ⧸ D) = (e₀ * b * a : G) := by
      rw [mul_assoc, hεp, mul_assoc]
    simp only [fn]
    rw [h3, hεp', hεp q a, ite_eq_left he₀Z.1, ite_eq_left he₀Z.2, ite_eq_right M.third, h1, h2]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨col, Af⟩ := switch_all H A.I A.valid (T.image τ ∪ X) (by
    intro e he g hg
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨e, heT, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨u, hu, rfl⟩ := hex_left.1 hg
      rw [← zpow_mul, A.out_left (hwN _)]; exact hTa e heT u hu
    · obtain ⟨q, -, rfl⟩ := hX e he
      obtain ⟨u, hu, rfl⟩ := hex_left.1 hg
      rw [← zpow_mul, A.out_left (hwN _)]; exact M.hexa u hu) (by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨e, heT, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨f, hf1, hf2, d1, d2, d3⟩ := hfree e heT
      let v : ℤ → ℚ := fun l => if l = 0 then f ((1 : G) : G ⧸ D) else f (e₀ * b * a : G)
      have hv : ∀ z ∈ Z, f z = v 0 := fun z hz => by simp only [v, ite_true]; exact hf1 _ hz _ h1Z
      obtain ⟨v1, v2, v3⟩ := hτ f v hv e heT
      refine ⟨fn f v, hfn f v, fun e' he' => ?_, by rwa [v1, v2], by rwa [v1, v3], by rwa [v2, v3]⟩
      obtain ⟨hne, he'⟩ := Finset.mem_erase.1 he'
      rcases Finset.mem_union.1 he' with he' | he'
      · obtain ⟨e', heT', rfl⟩ := Finset.mem_image.1 he'
        obtain ⟨u1, u2, u3⟩ := hτ f v hv e' heT'
        have := hf2 e' heT' fun h => hne (by rw [h])
        exact ⟨by rw [u1, u2]; exact this.1, by rw [u1, u3]; exact this.2⟩
      · obtain ⟨q, hq, rfl⟩ := hX e' he'
        obtain ⟨u1, u2, u3⟩ := hεv f v q hq
        have n1 : (2 * (q : ℤ) + 1) ≠ 0 := by omega
        have n2 : (2 * (q : ℤ) + 2) ≠ 0 := by omega
        exact ⟨by rw [u1, u2]; simp only [v, n1, n2, ite_false],
          by rw [u1, u3]; simp only [v, n1, ite_false]⟩
    · obtain ⟨q, hq, rfl⟩ := hX e he
      let v : ℤ → ℚ := fun l => if l = 2 * q + 1 then 1 else if l = 2 * q + 2 then 2 else 0
      obtain ⟨v1, v2, v3⟩ := hεv (fun _ => 0) v q hq
      have w1 : v (2 * q + 1) = 1 := by simp [v]
      have w2 : v (2 * q + 2) = 2 := by
        simp only [v, ite_true]
        rw [ite_eq_right (by omega)]
      have w0 : v 0 = 0 := by
        simp only [v]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨fn (fun _ => 0) v, hfn (fun _ => 0) v, fun e' he' => ?_, by rw [v1, v2, w1, w2]; norm_num,
        by rw [v1, v3, w1]; norm_num, by rw [v2, v3, w2]; norm_num⟩
      obtain ⟨hne, he'⟩ := Finset.mem_erase.1 he'
      rcases Finset.mem_union.1 he' with he' | he'
      · obtain ⟨e', heT', rfl⟩ := Finset.mem_image.1 he'
        obtain ⟨u1, u2, u3⟩ := hτ (fun _ => 0) v (fun _ _ => w0.symm) e' heT'
        exact ⟨by rw [u1, u2], by rw [u1, u3]⟩
      · obtain ⟨q', hq', rfl⟩ := hX e' he'
        have hqq : q' ≠ q := fun h => hne (by rw [h])
        obtain ⟨u1, u2, u3⟩ := hεv (fun _ => 0) v q' hq'
        have x1 : v (2 * q' + 1) = 0 := by
          simp only [v]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have x2 : v (2 * q' + 2) = 0 := by
          simp only [v]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact ⟨by rw [u1, u2, x1, x2], by rw [u1, u3, x1]⟩)
  -- everything is joined
  refine hamilton_of_switch A.I Af fun R hR0 hRS => ?_
  have hRr : ∀ u v, F.Reachable u v → R u v := by
    rintro u v ⟨p⟩
    induction p with
    | nil => exact R.refl _
    | cons h _ ih => exact R.trans (hR0 _ _ h) ih
  have hRD : ∀ u v : G, (u : G ⧸ D) = v → (u : G ⧸ D) ∉ Z → R u v := by
    intro u v h hu
    have h1 : u⁻¹ * v ∈ D := QuotientGroup.eq.1 h
    have key : ∀ d ∈ D, R u (u * d) := by
      intro d hd
      have stp : ∀ x ∈ D, R u (u * x) → ∀ y, (y = b ∨ y = c) → R u (u * (x * y)) := by
        intro x hx h y hy
        refine R.trans h ?_
        rw [← mul_assoc]
        refine hRr _ _ (A.edge (Or.inr hy) _ ?_)
        rw [houta _ fun h2 => hu (by
          have := h2.1; rwa [QuotientGroup.mk_mul_of_mem u hx] at this)]
        rcases hy with rfl | rfl
        exacts [A.I.ab.symm, A.I.ac.symm]
      rw [hD] at hd
      induction hd using Subgroup.closure_induction_right with
      | one => rw [mul_one]
      | mul_right x hx y hy h => exact stp x (hD ▸ hx) h y (by simpa using hy)
      | mul_inv_cancel x hx y hy h =>
        have hy' : y = b ∨ y = c := by simpa using hy
        have : y⁻¹ = y := by
          rcases hy' with rfl | rfl
          exacts [inv_eq_of_mul_eq_one_left A.I.b2, inv_eq_of_mul_eq_one_left A.I.c2]
        rw [this]; exact stp x (hD ▸ hx) h y hy'
    have := key _ h1
    rwa [mul_inv_cancel_left] at this
  have hl1 : lab 1 = 0 := by rw [hlab 0 1 (by simp)]; simp
  let σ : G ⧸ D → G := fun p => if p ∈ Z then 1 else p.out
  have hσ : ∀ g : G, ((g : G ⧸ D) ∈ Z → lab g = 0) → R g (σ g) := by
    intro g hg
    simp only [σ]
    by_cases hz : (g : G ⧸ D) ∈ Z
    · rw [ite_eq_left hz]
      exact hRr _ _ (hsamelab _ _ hz h1Z (by rw [hg hz, hl1]))
    · rw [ite_eq_right hz]
      exact hRD _ _ (QuotientGroup.out_eq' _).symm hz
  have hall := hT (R.comap σ) ⟨fun x hx y hy => by
      change R (σ x) (σ y)
      simp only [σ]
      rw [ite_eq_left (Finset.mem_coe.1 hx), ite_eq_left (Finset.mem_coe.1 hy)], fun e he => by
      obtain ⟨h1, h2⟩ := hRS (τ e) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
      have g0 : ∀ g ∈ hexagon a b e, R ((w ^ J) ^ ν e * g) (σ (g : G)) := fun g hg => by
        have := hσ ((w ^ J) ^ ν e * g) (hν e he _ (hex_left.2 ⟨g, hg, rfl⟩))
        rwa [M.fix] at this
      have q0 := g0 e (mem_hex.2 (by simp))
      have q1 := g0 (e * a) (mem_hex.2 (by simp))
      have q2 := g0 (e * b * a) (mem_hex.2 (by simp))
      rw [← mul_assoc] at q1
      rw [← mul_assoc, ← mul_assoc] at q2
      exact ⟨R.trans (R.symm q0) (R.trans h1 q1), R.trans (R.symm q0) (R.trans h2 q2)⟩⟩
  have hgood : ∀ g : G, ((g : G ⧸ D) ∈ Z → lab g = 0) → R 1 g := fun g hg =>
    R.trans (hσ 1 fun _ => hl1) (R.trans (hall _ _) (R.symm (hσ g hg)))
  have hone : ∀ g, R 1 g := by
    intro g
    by_cases hg : (g : G ⧸ D) ∈ Z → lab g = 0
    · exact hgood g hg
    push Not at hg
    obtain ⟨hz, hl⟩ := hg
    have hb := hlt g
    obtain ⟨q, hq⟩ : ∃ q : ℕ, lab g = 2 * q + 1 ∨ lab g = 2 * q + 2 :=
      ⟨((lab g - 1) / 2).toNat, by omega⟩
    have hq2 : 2 * q + 2 < k := by omega
    obtain ⟨h1, h2⟩ := hRS (ε q) (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))
    obtain ⟨l1, l2⟩ := hε1 q hq2
    have h3 : ((ε q * b * a : G) : G ⧸ D) ∉ Z := by
      rw [mul_assoc, hεp, ← mul_assoc]; exact M.third
    have h4 : R 1 (ε q) := R.trans (hgood _ fun h => absurd h h3) (R.symm h2)
    rcases hq with hq | hq
    · exact R.trans h4 (hRr _ _ (hsamelab _ _ (by rw [hεp']; exact he₀Z.1) hz (by rw [l1, hq])))
    · exact R.trans (R.trans h4 h1)
        (hRr _ _ (hsamelab _ _ (by rw [hεp]; exact he₀Z.2) hz (by rw [l2, hq])))
  exact fun x y => R.trans (R.symm (hone x)) (hone y)

/-- The same for any way to decide equality. -/
theorem hamilton_of_many [Fintype G] [DecidableEq G] {N : Subgroup G} {r : ℕ} {s : ℕ → G} {m : ℕ}
    {χ : G →* ℤˣ} (A : Arcs a b c N r s m χ) {D : Subgroup G}
    (hD : D = Subgroup.closure {b, c}) {Z : Finset (G ⧸ D)} {w : G}
    {J t : ℤ} {e₀ : G} (M : Many a b c D N r s Z w J t e₀) {T : Finset G}
    (hT : JoinsAll a b (Z : Set (G ⧸ D)) T)
    (hTc : 2 * T.card + Z.card = Nat.card (G ⧸ D)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  convert hamilton_of_many_classical A hD M hT hTc

end ShortRel
