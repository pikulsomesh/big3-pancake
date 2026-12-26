import Order4.Data

/-! The two families of exceptional groups: the points are the edges of a cube, or the vertices of
an octahedron. -/

namespace Order4

universe u

open TheoremD (Invs)

variable {G : Type u} [Group G] {x : Fin 3 → G} {N : Subgroup G} {W : Word}
  {T : ℕ → Fin 3 → ℕ} {col : ℕ → Fin 3}

/-- `take i`, then `take m`, then back along `take i`. -/
def conjWord (W : Word) (i m : ℕ) : Word := W.take i ++ (W.take m ++ (W.take i).reverse)

lemma ev_mk (N : Subgroup G) [N.Normal] (w : Word) :
    ev (fun s => (x s : G ⧸ N)) w = ((ev x w : G) : G ⧸ N) := by
  induction w with
  | nil => rfl
  | cons s w ih => rw [ev_cons, ev_cons, ih]; rfl

section Inj
variable [N.Normal] (hT : Tab W T col)
  (hmul : ∀ k < 48, ∀ s, ((ev x (W.take k) * x s : G) : G ⧸ N) = (ev x (W.take (T k s)) : G))
include hT hmul

lemma walk_ev (w : Word) (k : ℕ) (hk : k < 48) : walk T k w < 48 ∧
    ((ev x (W.take k) * ev x w : G) : G ⧸ N) = (ev x (W.take (walk T k w)) : G) := by
  induction w generalizing k with
  | nil => exact ⟨hk, by simp [walk]⟩
  | cons s w ih =>
    obtain ⟨h1, h2⟩ := ih (T k s) (hT.lt k hk s)
    refine ⟨h1, ?_⟩
    rw [ev_cons, ← mul_assoc, QuotientGroup.mk_mul, hmul k hk s, ← QuotientGroup.mk_mul, h2]
    rfl

omit hmul in
lemma walk_back (w : Word) (k : ℕ) (hk : k < 48) :
    walk T (walk T k w) w.reverse = k := by
  induction w generalizing k with
  | nil => rfl
  | cons s w ih =>
    have h := ih (T k s) (hT.lt k hk s)
    rw [List.reverse_cons]
    unfold walk at *
    rw [List.foldl_append, List.foldl_cons, List.foldl_cons, h]
    exact hT.back k hk s

/-- Two classes agree only if `(ac)² ∈ N`. -/
lemma rep_of_mul (hx2 : ∀ s, x s * x s = 1) (χ : G →* ℤˣ) (hχ : ∀ s, χ (x s) = -1)
    (hN : ∀ n ∈ N, χ n = 1) (hac : ev x [0, 2, 0, 2] ∉ N) (wit : ℕ → ℕ × ℕ)
    (hwit : ∀ m < 48, m = 0 ∨ m % 2 = 1 ∨
      walk T 0 (conjWord W (wit m).1 m ++ conjWord W (wit m).2 m) = walk T 0 [0, 2, 0, 2]) :
    Rep x N W T := by
  refine ⟨hmul, fun k hk j hj hkj => ?_⟩
  have h0 : ((ev x (W.take 0) : G) : G ⧸ N) = 1 := by simp
  -- go back along `take k`
  set m := walk T j (W.take k).reverse with hm
  obtain ⟨m1, m2⟩ := walk_ev hT hmul (W.take k).reverse j hj
  have hmN : ev x (W.take m) ∈ N := by
    rw [← QuotientGroup.eq_one_iff, hm, ← m2, QuotientGroup.mk_mul, ← hkj, ← QuotientGroup.mk_mul,
      ev_reverse hx2, mul_inv_cancel]; rfl
  have hk0 : walk T 0 (W.take k) = k := by
    clear m1 m2 hmN hm m hkj
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < W.length := by rw [hT.len]; omega
      have h1 := hT.next k (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'] at h1
      rw [List.take_add_one, List.getElem?_eq_getElem hk']
      unfold walk at *
      rw [List.foldl_append, ih (by omega)]
      simp only [Option.getD_some, Option.toList_some] at h1 ⊢
      rw [h1]; omega
  rcases hwit m m1 with h | h | h
  · -- `m = 0`
    have h1 := walk_back hT (W.take k) 0 (by norm_num)
    rw [hk0] at h1
    have h2 := walk_back hT (W.take k).reverse j hj
    have h3 := walk_back hT (W.take k).reverse k hk
    rw [← hm, h] at h2
    rw [h1] at h3
    exact h3.symm.trans h2
  · -- odd length
    exfalso
    have h1 := hN _ hmN
    have h2 : ∀ w : Word, χ (ev x w) = (-1) ^ w.length := by
      intro w
      induction w with
      | nil => simp
      | cons s w ih => rw [ev_cons, map_mul, ih, hχ, List.length_cons, pow_succ']
    rw [h2, List.length_take, hT.len, min_eq_left (by omega),
      Odd.neg_one_pow (Nat.odd_iff.2 h)] at h1
    exact absurd h1 (by decide)
  · exfalso
    apply hac
    have hc : ∀ i, ev x (conjWord W i m) ∈ N := by
      intro i
      rw [conjWord, ev_append, ev_append, ev_reverse hx2, ← mul_assoc]
      exact Subgroup.Normal.conj_mem inferInstance _ hmN _
    have h1 := (walk_ev hT hmul (conjWord W (wit m).1 m ++ conjWord W (wit m).2 m) 0
      (by norm_num)).2
    have h2 := (walk_ev hT hmul [0, 2, 0, 2] 0 (by norm_num)).2
    rw [h, ← h2, ev_append] at h1
    rw [List.take_zero, ev_nil, one_mul, one_mul] at h1
    rw [← QuotientGroup.eq_one_iff, ← h1, QuotientGroup.eq_one_iff]
    exact N.mul_mem (hc _) (hc _)

end Inj

/-- The table is correct if chains prove it. -/
lemma mul_of_cert [N.Normal] (hx2 : ∀ s, x s * x s = 1) {B : List Word} (hB : ∀ r ∈ B, ev x r ∈ N)
    {R : List (Word × Word)} (hR : R.all (okRule B) = true) {cert : List (List (List (ℕ × ℕ)))}
    (h : ∀ k < 48, ∀ s : Fin 3, run R (W.take k ++ [s]) ((cert.getD k []).getD s []) =
      W.take (T k s)) (k : ℕ) (hk : k < 48) (s : Fin 3) :
    ((ev x (W.take k) * x s : G) : G ⧸ N) = (ev x (W.take (T k s)) : G) := by
  have h1 := ev_run (ev_rules (x := fun s => (x s : G ⧸ N)) (fun s => by
    rw [← QuotientGroup.mk_mul, hx2]; rfl) (fun r hr => by
    rw [ev_mk, QuotientGroup.eq_one_iff]; exact hB r hr) hR)
    ((cert.getD k []).getD s []) (W.take k ++ [s])
  rw [h k hk s, ev_mk, ev_mk] at h1
  rw [h1]; simp

/-- The relators for the edges of a cube. -/
def cubeRel : List Word := [[0, 0], [1, 1], [2, 2], [0, 1, 0, 1, 0, 1], [0, 2, 0, 2, 0, 2, 0, 2],
  [1, 2, 1, 2]]

/-- The relators for the vertices of an octahedron. -/
def octRel : List Word := [[0, 0], [1, 1], [2, 2], [0, 1, 0, 1, 0, 1], [0, 2, 0, 2, 0, 2, 0, 2],
  [1, 2, 1, 2, 1, 2, 1, 2], [0, 1, 2, 1, 0, 1, 2, 1]]

/-- The relators that hold in `G`. -/
def mainRel : List Word := [[0, 0], [1, 1], [2, 2], [0, 1, 0, 1, 0, 1], [0, 2, 0, 2, 0, 2, 0, 2]]

lemma cubeTab : Tab cubeW cubeT cubeCol := by
  constructor <;> decide +kernel
lemma octTab : Tab octW octT octCol := by
  constructor <;> decide +kernel

section Main
variable [Fintype G] [DecidableEq G] {a b c : G}

omit [Fintype G] [DecidableEq G] in
lemma vec_sq (I : Invs a b c) (s : Fin 3) : ![a, b, c] s * ![a, b, c] s = 1 := by
  fin_cases s; exacts [I.a2, I.b2, I.c2]

omit [Fintype G] [DecidableEq G] in
lemma ev_main (I : Invs a b c) (h3 : (a * b) ^ 3 = 1) (h4 : (a * c) ^ 4 = 1) :
    ∀ r ∈ mainRel, ev ![a, b, c] r = 1 := by
  simp only [mainRel, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp only [ev_cons, ev_nil, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨I.a2, I.b2, I.c2, ?_, ?_⟩
  · rw [← h3]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  · rw [← h4]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- The groups whose points are the edges of a cube. -/
theorem hamilton_cube (I : Invs a b c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (h3 : (a * b) ^ 3 = 1) (h4 : (a * c) ^ 4 = 1) (χ : G →* ℤˣ) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (hN : (Subgroup.zpowers ((b * c) ^ 2)).Normal)
    (hac : (a * c) ^ 2 ∉ Subgroup.zpowers ((b * c) ^ 2)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hx2 := vec_sq I
  have hm := ev_main I h3 h4
  have hmul := mul_of_cert (N := Subgroup.zpowers ((b * c) ^ 2)) (W := cubeW) (T := cubeT) hx2
    (B := cubeRel) (by
      have h1 : ∀ r ∈ mainRel, ev ![a, b, c] r ∈ Subgroup.zpowers ((b * c) ^ 2) := fun r hr => by
        rw [hm r hr]; exact Subgroup.one_mem _
      simp only [mainRel, cubeRel, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true] at h1 ⊢
      refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, ?_⟩
      convert Subgroup.mem_zpowers ((b * c) ^ 2) using 1
      simp [pow_two, mul_assoc])
    (R := cubeRules) (by decide +kernel) (cert := cubeCert) (by decide +kernel)
  have hrep := rep_of_mul cubeTab hmul hx2 χ (by intro s; fin_cases s; exacts [xa, xb, xc]) (by
      rintro _ ⟨i, rfl⟩; simp [xb, xc]) (by
      convert hac using 1; simp [pow_two, mul_assoc]) cubeWit (by decide +kernel)
  refine hamilton_of_table cubeTab hrep I hgen ?_
  have h5 := ev_run (ev_rules hx2 hm (R := cubeRules') (by decide +kernel)) cubeChain cubeW
  rw [← h5, show run cubeRules' cubeW cubeChain = [1, 2, 1, 2] by decide +kernel]
  congr 1
  simp [pow_two, mul_assoc]

/-- The relators that hold in `G` for the octahedron. -/
def octRel' : List Word := mainRel ++ [[0, 2, 1, 2, 1, 2, 0, 1, 2, 1]]

omit [Fintype G] [DecidableEq G] in
/-- In the octahedron case `a` conjugates `cbcbc` to `bcb`. With `y = ac`, `s = (bc)²`, `z = s²`
and `(ys)² = zδ` one finds `δ⁴ = 1` and `z³ = δ⁴`, and `δ` is a power of `z`. -/
lemma oct_relation (I : Invs a b c) (h3 : (a * b) ^ 3 = 1) (h4 : (a * c) ^ 4 = 1)
    (hza : a * (b * c) ^ 4 * a = ((b * c) ^ 4)⁻¹)
    (hcomm : (a * (c * b * c * b * c)) ^ 2 ∈ Subgroup.zpowers ((b * c) ^ 4)) :
    (a * (c * b * c * b * c)) ^ 2 = (b * c) ^ 4 := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  obtain ⟨r, hr⟩ : ∃ r, r = b * c := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = a * c := ⟨_, rfl⟩
  have hri : r⁻¹ = c * b := by rw [hr, mul_inv_rev, ib, ic]
  have hyr : y * r⁻¹ = a * b := by
    rw [hy, hri, mul_assoc, ← mul_assoc c c, I.c2, one_mul]
  have hys : a * (c * b * c * b * c) = y * r ^ 2 := by
    rw [hy, hr, pow_two]; simp only [mul_assoc]
  rw [← hr] at hza hcomm ⊢
  rw [hys] at hcomm ⊢
  rw [← hy] at h4
  rw [← hyr] at h3
  -- `z` is central in the group of `r` and `y`
  have hcy : Commute (r ^ 4) y := by
    have h1 : c * r ^ 4 * c = (r ^ 4)⁻¹ := by
      have : c * r * c⁻¹ = r⁻¹ := by rw [hri, ic, hr]; rw [mul_assoc c, mul_assoc, I.c2, mul_one]
      have h2 : c * r ^ 4 * c⁻¹ = (c * r * c⁻¹) ^ 4 := (conj_pow).symm
      rw [ic] at h2 this
      rw [h2, this, inv_pow]
    have h2 : y * r ^ 4 * y⁻¹ = r ^ 4 := by
      have : y * r ^ 4 * y⁻¹ = a * (c * r ^ 4 * c) * a := by
        rw [hy, mul_inv_rev, ia, ic]; simp only [mul_assoc]
      rw [this, h1]
      have h3 := congrArg (·⁻¹) hza
      simpa [mul_assoc, ia] using h3
    exact (mul_inv_eq_iff_eq_mul.1 h2).symm
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (r ^ 4)⁻¹ * (y * r ^ 2) ^ 2 := ⟨_, rfl⟩
  have hδz : δ ∈ Subgroup.zpowers (r ^ 4) := by
    rw [hδ]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) hcomm
  obtain ⟨i, hi⟩ := hδz
  have hi : (r ^ 4) ^ i = δ := hi
  have hδy : Commute δ y := hi ▸ hcy.zpow_left i
  have hδr : Commute δ r := hi ▸ (Commute.pow_left (Commute.refl r) 4).zpow_left i
  have e1 : r ^ 2 * y * (r ^ 2)⁻¹ = δ * y⁻¹ := by
    have h1 : y * r ^ 2 * (y * r ^ 2) = r ^ 4 * δ := by rw [hδ, pow_two (y * r ^ 2)]; group
    have h2 : r ^ 2 * y * r ^ 2 = y⁻¹ * (r ^ 4 * δ) := by rw [← h1]; group
    have h3 : r ^ 2 * y * (r ^ 2)⁻¹ = r ^ 2 * y * r ^ 2 * (r ^ 4)⁻¹ := by group
    rw [h3, h2, (hδr.pow_right 4).symm.eq, ← mul_assoc, mul_inv_cancel_right]
    exact hδy.inv_right.symm.eq
  have hδ4 : δ ^ 4 = 1 := by
    have h1 : (r ^ 2 * y * (r ^ 2)⁻¹) ^ 4 = r ^ 2 * y ^ 4 * (r ^ 2)⁻¹ := conj_pow
    rwa [e1, h4, mul_one, mul_inv_cancel, hδy.inv_right.mul_pow, inv_pow, h4, inv_one,
      mul_one] at h1
  -- `x = ab`
  obtain ⟨x, hx⟩ : ∃ x, x = y * r⁻¹ := ⟨_, rfl⟩
  rw [← hx] at h3
  have hyx : y = x * r := by rw [hx, inv_mul_cancel_right]
  have hxx : x * x = x⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← h3]; simp only [pow_succ, pow_zero, one_mul]
  have e2 : x⁻¹ * r * x⁻¹ * r = δ⁻¹ * r ^ 4 := by
    have h1 : y⁻¹ * (r ^ 2 * y * (r ^ 2)⁻¹) = δ * y⁻¹ * y⁻¹ := by
      rw [e1, ← mul_assoc, hδy.inv_right.eq]
    have h2 : r ^ 2 * y⁻¹ * (r ^ 2)⁻¹ = δ⁻¹ * y := by
      have : r ^ 2 * y⁻¹ * (r ^ 2)⁻¹ = (r ^ 2 * y * (r ^ 2)⁻¹)⁻¹ := by group
      rw [this, e1, mul_inv_rev, inv_inv, hδy.inv_left.eq]
    have h5 : x⁻¹ * r * x⁻¹ * r = r * y⁻¹ * (r ^ 2 * y⁻¹ * (r ^ 2)⁻¹) * r ^ 3 := by
      have : r ^ 3 = r ^ 2 * r := pow_succ r 2
      rw [hx, this, mul_inv_rev, inv_inv, ← mul_assoc _ (r ^ 2) r, ← mul_assoc _ _ (r ^ 2)⁻¹]
      rw [mul_assoc _ (r ^ 2)⁻¹, inv_mul_cancel, mul_one, pow_two]
      simp only [mul_assoc]
    rw [h5, h2, hδy.inv_left.eq]
    have h6 : r * y⁻¹ * (y * δ⁻¹) * r ^ 3 = r * δ⁻¹ * r ^ 3 := by group
    rw [h6, ← hδr.inv_left.eq]; group
  have e3 : x * y * x⁻¹ = δ⁻¹ * r ^ 3 := by
    have h1 : x * y * x⁻¹ = x⁻¹ * r * x⁻¹ * r * r⁻¹ := by
      rw [mul_inv_cancel_right, ← hxx, hyx]; simp only [mul_assoc]
    rw [h1, e2]; group
  have h12 : (r ^ 4) ^ 3 = 1 := by
    have h1 : (x * y * x⁻¹) ^ 4 = x * y ^ 4 * x⁻¹ := conj_pow
    rw [e3, h4, mul_one, mul_inv_cancel, (hδr.inv_left.pow_right 3).mul_pow, inv_pow, hδ4,
      inv_one, one_mul, ← pow_mul] at h1
    rw [← pow_mul]; exact h1
  have hδ3 : δ ^ 3 = 1 := by
    rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h12, one_zpow]
  have hδ1 : δ = 1 := by
    have : δ ^ 4 = δ ^ 3 * δ := pow_succ δ 3
    rwa [hδ4, hδ3, one_mul, eq_comm] at this
  rw [hδ1, eq_comm, inv_mul_eq_one] at hδ
  exact hδ.symm

/-- The groups whose points are the vertices of an octahedron. -/
theorem hamilton_oct (I : Invs a b c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (h3 : (a * b) ^ 3 = 1) (h4 : (a * c) ^ 4 = 1) (χ : G →* ℤˣ) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (hN : (Subgroup.zpowers ((b * c) ^ 4)).Normal)
    (hza : a * (b * c) ^ 4 * a = ((b * c) ^ 4)⁻¹)
    (hcomm : (a * (c * b * c * b * c)) ^ 2 ∈ Subgroup.zpowers ((b * c) ^ 4))
    (hac : (a * c) ^ 2 ∉ Subgroup.zpowers ((b * c) ^ 4)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hx2 := vec_sq I
  have hm := ev_main I h3 h4
  have hrel : ev ![a, b, c] [0, 2, 1, 2, 1, 2, 0, 1, 2, 1] = 1 := by
    have h1 := oct_relation I h3 h4 hza hcomm
    have e : ev ![a, b, c] [0, 2, 1, 2, 1, 2, 0, 1, 2, 1] =
        (a * (c * b * c * b * c)) ^ 2 * (c * b * c * b * c)⁻¹ * (b * c * b) := by
      simp [pow_two, mul_assoc]
    rw [e, h1]
    simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
    have h2 := ev_run (x := ![a, b, c]) (R := [([1, 1], []), ([2, 2], [])]) (by
      intro q hq; simp at hq
      rcases hq with rfl | rfl <;> simp [I.b2, I.c2])
      [(7, 1), (6, 0), (5, 1), (4, 0), (3, 1), (2, 0), (1, 1), (0, 0)]
      [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1]
    rw [show run [([1, 1], []), ([2, 2], [])] [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1]
      [(7, 1), (6, 0), (5, 1), (4, 0), (3, 1), (2, 0), (1, 1), (0, 0)] = [] by decide] at h2
    simpa [pow_succ, mul_assoc] using h2.symm
  have hm' : ∀ r ∈ octRel', ev ![a, b, c] r = 1 := by
    intro r hr
    rcases List.mem_append.1 hr with h | h
    · exact hm r h
    · rw [List.mem_singleton.1 h]; exact hrel
  have hmul := mul_of_cert (N := Subgroup.zpowers ((b * c) ^ 4)) (W := octW) (T := octT) hx2
    (B := octRel) (by
      have h1 : ∀ r ∈ mainRel, ev ![a, b, c] r ∈ Subgroup.zpowers ((b * c) ^ 4) := fun r hr => by
        rw [hm r hr]; exact Subgroup.one_mem _
      simp only [mainRel, octRel, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true] at h1 ⊢
      refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, ?_, ?_⟩
      · convert Subgroup.mem_zpowers ((b * c) ^ 4) using 1
        simp [pow_succ, mul_assoc]
      · have h5 : ev ![a, b, c] [0, 1, 2, 1, 0, 1, 2, 1] = a * (b * c) ^ 4 * a := by
          have h6 := ev_run (x := ![a, b, c]) (R := [([0, 0], []), ([1, 1], []), ([2, 2], [])]) (by
            intro q hq; simp at hq
            rcases hq with rfl | rfl | rfl <;> simp [I.a2, I.b2, I.c2])
            [(9, 0), (8, 2), (7, 1), (6, 2), (5, 1), (4, 2)]
            ([0, 1, 2, 1, 2, 1, 2, 1, 2, 0] ++ [0, 2, 1, 2, 1, 2, 0, 1, 2, 1])
          rw [ev_append, hrel, mul_one] at h6
          refine Eq.trans ?_ (h6.trans ?_)
          · congr 1
          · simp [pow_succ, mul_assoc]
        rw [h5, hza]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _))
    (R := octRules) (by decide +kernel) (cert := octCert) (by decide +kernel)
  have hrep := rep_of_mul octTab hmul hx2 χ (by intro s; fin_cases s; exacts [xa, xb, xc]) (by
      rintro _ ⟨i, rfl⟩; simp [xb, xc]) (by
      convert hac using 1; simp [pow_two, mul_assoc]) octWit (by decide +kernel)
  refine hamilton_of_table octTab hrep I hgen ?_
  have h5 := ev_run (ev_rules hx2 hm' (R := octRules') (by decide +kernel)) octChain octW
  rw [← h5, show run octRules' octW octChain = [2, 1, 2, 1, 2, 1, 2, 1] by decide +kernel]
  rw [← Subgroup.zpowers_inv]
  congr 1
  rw [← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
  simp [pow_succ, mul_assoc]

end Main

end Order4
