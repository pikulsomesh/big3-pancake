import Girth6.One

/-! With one block, a quadratic form vanishes on all even functions on links. This makes the graph
bipartite. -/

open Finset Module

namespace Girth6

section Form
variable {F : Type*} [Field F] [CharP F 2]

/-- Sum of the products of two different entries. -/
def e2 (f : Fin 6 → F) : F :=
  f 0 * (f 1 + f 2 + f 3 + f 4 + f 5) + f 1 * (f 2 + f 3 + f 4 + f 5) + f 2 * (f 3 + f 4 + f 5)
    + f 3 * (f 4 + f 5) + f 4 * f 5

/-- The quadratic form on one hexagon. -/
def q6 (f : Fin 6 → F) : F := e2 f + (f 0 * f 0 + f 2 * f 2 + f 4 * f 4)

lemma q6_add (f g : Fin 6 → F) (hf : ∑ i, f i = 0) :
    q6 (fun i => f i + g i) = q6 f + q6 g + ∑ i, f i * g i := by
  rw [Fin.sum_univ_six] at hf ⊢
  unfold q6 e2
  linear_combination (g 0 + g 1 + g 2 + g 3 + g 4 + g 5) * hf
    + (f 0 * g 0 + f 2 * g 2 + f 4 * g 4
      - (f 0 * g 0 + f 1 * g 1 + f 2 * g 2 + f 3 * g 3 + f 4 * g 4 + f 5 * g 5)) * two0 (F := F)

omit [CharP F 2] in
lemma q6_smul (c : F) (f : Fin 6 → F) : q6 (fun i => c * f i) = c * c * q6 f := by
  unfold q6 e2; ring

lemma q6_const (c : F) : q6 (fun _ => c) = 0 := by
  unfold q6 e2; linear_combination 9 * c * c * two0 (F := F)

lemma q6_val (u v : F) (p : Fin 3 → F) : q6 (fun i => u * p (sa i) + v * p (sb i)) = 0 := by
  unfold q6 e2
  simp only [sa, sb, Fin.isValue, Matrix.cons_val]
  linear_combination (u + v) ^ 2 * (p 0 + p 1 + p 2) ^ 2 * two0 (F := F)

/-- The sum over all hexagons. -/
def qq {H : Type*} [Fintype H] (f : H × Fin 6 → F) : F := ∑ h, q6 fun i => f (h, i)

end Form

variable {H : Type*} [DecidableEq H] [Fintype H] {τ : H × Fin 6 → H × Fin 6}
  {P : H → Fin 3 → Rat2 (H × Bool)}

/-- Even functions on links, over a field `F`. -/
abbrev Ev (F : Type*) [Field F] (τ : H × Fin 6 → H × Fin 6) : Submodule F (H × Fin 6 → F) :=
  AT F τ fun _ => True

lemma qq_ka {F : Type*} [Field F] [CharP F 2] {f : H × Fin 6 → F} (hf : f ∈ Ev F τ) :
    qq (ka f) = qq f := by
  refine Finset.sum_congr rfl fun h _ => ?_
  have := q6_add (fun i => f (h, i)) (fun _ => f (h, 0)) (hf.2.2 h trivial)
  rw [q6_const, ← Finset.sum_mul, hf.2.2 h trivial, zero_mul, add_zero, add_zero] at this
  exact this

lemma ka_dot {F : Type*} [Field F] [CharP F 2] (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x)
    {f g : H × Fin 6 → F} (hf : f ∈ Ev F τ) (hg : g ∈ Ev F τ) : ∑ x, ka f x * ka g x = 0 := by
  rw [← sum_link inv ne (fun x => f x * g x) fun x => by rw [hf.1, hg.1], Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e1 := hf.2.2 h trivial
  have e2 := hg.2.2 h trivial
  simp only [ka_apply, Fin.sum_univ_six] at *
  linear_combination g (h, 0) * e1 + f (h, 0) * e2 + 3 * f (h, 0) * g (h, 0) * two0 (F := F)

lemma vl_mem_Ev (hP : P ∈ GSol τ) (s : Finset H) : vl P s ∈ Ev (Rat2 (Bool × H × Bool)) τ := by
  refine ⟨shP_mem hP s, fun h hh => absurd trivial hh, fun h _ => ?_⟩
  simp only [vl, val, Fin.sum_univ_six, sa, sb]
  simp only [Fin.isValue, Matrix.cons_val]
  linear_combination ((sh s (gu h) + sh s (gv h)) *
    (shP s P h 0 + shP s P h 1 + shP s P h 2)) * two0 (F := Rat2 (Bool × H × Bool))

/-- All even functions on links are combinations of the shifted solutions. -/
lemma Good.Ev_le (G : Good τ) (hP : P ∈ GSol τ) (hn : ∀ h, NC (P h)) (hne : Nonempty H) :
    Submodule.map ka (Ev (Rat2 (Bool × H × Bool)) τ)
      = ZT P (fun _ => ()) fun _ => True := by
  classical
  let F := Rat2 (Bool × H × Bool)
  have hB : BlockMap P Unit (fun _ => ()) := ⟨fun _ => hne.elim fun h => ⟨h, rfl⟩,
    fun h k => ⟨fun _ => G.one_block hP hn h k, fun _ => rfl⟩⟩
  have h1 := le_finrank_ZT hB G.toRot hP hn (fun _ => True)
  symm
  have hle : ZT P (fun _ => ()) (fun _ => True) ≤ Submodule.map ka (Ev F τ) := by
    unfold ZT
    rw [Submodule.span_le]
    rintro _ ⟨b, -, s, -, rfl⟩
    refine ⟨vl P s, vl_mem_Ev hP s, ?_⟩
    funext x
    simp [rs, vec]
  refine Submodule.eq_of_le_of_finrank_le hle (le_trans ?_ h1)
  -- the dimension of the even functions
  have h2 := finrank_AT_le F G.inv G.ne (fun _ : H => True)
  have h3 := rr_count G.inv (fun _ : H => True)
  have h4 : Fintype.card (mono τ fun _ : H => True).ConnectedComponent ≤ 1 := by
    rw [Fintype.card_le_one_iff_subsingleton]
    refine ⟨fun c c' => ?_⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h a =>
      induction c' using SimpleGraph.ConnectedComponent.ind with
      | h b =>
        have h5 := G.conn (univ.filter fun k => (mono τ fun _ : H => True).connectedComponentMk k
          = (mono τ fun _ : H => True).connectedComponentMk a) ⟨a, by simp⟩ (by
          intro x hx
          simp only [mem_filter, mem_univ, true_and] at *
          rw [← hx]
          by_cases he : x.1 = (τ x).1
          · rw [← he]
          · have hadj : (mono τ fun _ : H => True).Adj x.1 (τ x).1 :=
              ⟨he, Or.inl ⟨Iff.rfl, x.2, rfl⟩⟩
            exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm)
        have h6 : b ∈ univ.filter fun k => (mono τ fun _ : H => True).connectedComponentMk k
          = (mono τ fun _ : H => True).connectedComponentMk a := by rw [h5]; exact mem_univ b
        exact ((mem_filter.1 h6).2).symm
  let ka' : Ev F τ →ₗ[F] (H × Fin 6 → F) := ka.domRestrict (Ev F τ)
  have h5 : LinearMap.range ka' = Submodule.map ka (Ev F τ) := LinearMap.range_domRestrict _ _
  have h6 : 1 ≤ finrank F (LinearMap.ker ka') := by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨⟨fun _ => 1, fun _ => rfl, fun _ _ _ => rfl, fun h _ => ?_⟩, ?_⟩, ?_⟩
    · simp only [Fin.sum_univ_six]
      linear_combination 3 * two0 (F := F)
    · rw [LinearMap.mem_ker]; funext x
      exact add_self _
    · intro h
      obtain ⟨h0⟩ := hne
      have := congrFun (congrArg (fun z => z.1.1) h) (h0, 0)
      exact one_ne_zero this
  have h7 := LinearMap.finrank_range_add_finrank_ker ka'
  rw [h5] at h7
  have h8 : ∀ i : DecidablePred fun _ : H => True, (@Finset.filter H (fun _ => True) i univ).card
      = Fintype.card H := fun i => by rw [← Finset.card_univ]; congr 1; ext x; simp
  rw [h8] at h2 h3 ⊢
  change finrank F (Submodule.map ka (Ev F τ)) ≤ _
  change 2 * (finrank F (Ev F τ) + _) ≤ _ at h2
  omega

/-- The quadratic form vanishes on all even functions on links. -/
theorem Good.qq_zero (G : Good τ) (hP : P ∈ GSol τ) (hn : ∀ h, NC (P h)) (hne : Nonempty H)
    {f : H × Fin 6 → Rat2 (Bool × H × Bool)} (hf : f ∈ Ev _ τ) : qq f = 0 := by
  let F := Rat2 (Bool × H × Bool)
  have key : ∀ z ∈ ZT P (fun _ => ()) (fun _ => True), qq z = 0 := by
    intro z hz
    have hEv : ∀ z ∈ ZT P (fun _ => ()) (fun _ => True), ∃ f ∈ Ev F τ, ka f = z := fun z hz => by
      rw [← G.Ev_le hP hn hne] at hz; exact hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, -, s, -, rfl⟩ := hz
      have : rs (fun _ : H => ()) b (vec P s) = ka (vl P s) := by funext x; simp [rs, vec]
      rw [this, qq_ka (vl_mem_Ev hP s)]
      exact Finset.sum_eq_zero fun h _ => q6_val _ _ _
    | zero => simp [qq, q6, e2]
    | add z z' hz hz' h1 h2 =>
      obtain ⟨f, hf, rfl⟩ := hEv z hz
      obtain ⟨g, hg, rfl⟩ := hEv z' hz'
      have h3 : qq (ka f + ka g) = qq (ka f) + qq (ka g) + ∑ x, ka f x * ka g x := by
        rw [Fintype.sum_prod_type]
        unfold qq
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        exact q6_add _ _ (by rw [ka_sum]; exact hf.2.2 h trivial)
      rw [h3, h1, h2, ka_dot G.inv G.ne hf hg]; simp
    | smul c z _ h1 =>
      have : qq (c • z) = c * c * qq z := by
        unfold qq
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => q6_smul _ _
      rw [this, h1, mul_zero]
  rw [← qq_ka hf]
  apply key
  rw [← G.Ev_le hP hn hne]
  exact ⟨f, hf, rfl⟩

/-! ### From the quadratic form to a two-colouring -/

/-- Parity of a position. -/
def par : Fin 6 → ZMod 2 := ![0, 1, 0, 1, 0, 1]

/-- Twice, as a map from `ZMod 2` to `ZMod 4`. -/
def dbl : ZMod 2 → ZMod 4 := ![0, 2]
/-- The lift to `0, 1`. -/
def lft : ZMod 2 → ZMod 4 := ![0, 1]

lemma dbl_add : ∀ a b, dbl (a + b) = dbl a + dbl b := by decide
lemma dbl_inj : ∀ a b, dbl a = dbl b → a = b := by decide
lemma lft_add : ∀ a b, lft (a + b) + lft (b + a) = dbl a + dbl b := by decide

lemma dbl_sum {X : Type*} (s : Finset X) (f : X → ZMod 2) : dbl (∑ x ∈ s, f x) = ∑ x ∈ s, dbl (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dbl_add, ih]

lemma lft_e2 : ∀ a b c d e f : ZMod 2, a + b + c + d + e + f = 0 →
    dbl (a * (b + c + d + e + f) + b * (c + d + e + f) + c * (d + e + f) + d * (e + f) + e * f)
      = lft a + lft b + lft c + lft d + lft e + lft f := by decide

/-- A sum over link ends, one link at a time. -/
lemma sum_pairs {M : Type*} [AddCommMonoid M] (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x) :
    ∃ L : Finset (H × Fin 6), ∀ f : H × Fin 6 → M, ∑ x, f x = ∑ x ∈ L, (f x + f (τ x)) := by
  let e := Fintype.equivFin (H × Fin 6)
  refine ⟨univ.filter fun x => e x < e (τ x), fun f => ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not univ fun x => e x < e (τ x)]
  congr 1
  refine Finset.sum_bij (fun x _ => τ x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at *
    rw [inv]
    exact lt_of_le_of_ne (not_lt.1 hx) fun h => ne x (e.injective h)
  · intro x _ y _ h; rw [← inv x, h, inv]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at *
    exact ⟨τ x, by rw [inv]; exact not_lt.2 hx.le, inv x⟩
  · intro x _; rw [inv]

/-- With a solution that is not constant on any hexagon, the vertices have a proper two-colouring:
`x h + par i` differs at the two ends of each link. -/
theorem Good.colouring (G : Good τ) (hP : P ∈ GSol τ) (hn : ∀ h, NC (P h)) (hne : Nonempty H) :
    ∃ x : H → ZMod 2, ∀ y : H × Fin 6, x y.1 + x (τ y).1 = 1 + par y.2 + par (τ y).2 := by
  classical
  let K := ZMod 2
  let t : H × Fin 6 → K := fun y => 1 + par y.2 + par (τ y).2
  let m : (H → K) →ₗ[K] (H × Fin 6 → K) :=
    { toFun := fun x y => x y.1 + x (τ y).1
      map_add' := fun x x' => by funext y; simp only [Pi.add_apply]; ring
      map_smul' := fun c x => by funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  suffices h : t ∈ LinearMap.range m by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, fun y => congrFun hx y⟩
  by_contra hcon
  obtain ⟨φ, hφ1, hφ2⟩ := Submodule.exists_le_ker_of_notMem hcon
  let l : H × Fin 6 → K := fun y => φ (Pi.single y 1)
  have hl : ∀ f, φ f = ∑ y, l y * f y := fun f => by
    conv_lhs => rw [← Finset.univ_sum_single f, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : (Pi.single y (f y) : H × Fin 6 → K) = f y • Pi.single y 1 := by
      ext z; by_cases h : z = y
      · subst h; simp
      · simp [h]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  let f : H × Fin 6 → K := fun y => l y + l (τ y)
  have reidx : ∀ g : H × Fin 6 → K, ∑ y, g (τ y) = ∑ y, g y := fun g =>
    Equiv.sum_comp (⟨τ, τ, G.inv, G.inv⟩ : Equiv.Perm (H × Fin 6)) g
  have hf : f ∈ Ev K τ := by
    refine ⟨fun y => ?_, fun h hh => absurd trivial hh, fun h _ => ?_⟩
    · simp only [f]; rw [G.inv, add_comm]
    · have h1 : φ (m (Pi.single h 1)) = 0 := hφ2 ⟨_, rfl⟩
      rw [hl] at h1
      change ∑ y, l y * ((Pi.single h 1 : H → K) y.1 + (Pi.single h 1 : H → K) (τ y).1) = 0 at h1
      have h2 : ∑ y, l y * (Pi.single h 1 : H → K) (τ y).1
          = ∑ y, l (τ y) * (Pi.single h 1 : H → K) y.1 := by
        rw [← reidx]
        exact Finset.sum_congr rfl fun y _ => by rw [G.inv]
      simp only [mul_add, Finset.sum_add_distrib] at h1
      rw [h2, ← Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_eq_single h] at h1
      · simpa [f] using h1
      · intro b _ hb; simp [hb]
      · simp
  -- the quadratic form vanishes at `f`
  let F := Rat2 (Bool × H × Bool)
  let ι : K →+* F := algebraMap K F
  have hq : qq f = 0 := by
    have h1 : (fun y => ι (f y)) ∈ Ev F τ := by
      refine ⟨fun y => congrArg ι (hf.1 y), fun h hh => absurd trivial hh, fun h _ => ?_⟩
      rw [← map_sum, hf.2.2 h trivial, map_zero]
    have h2 := G.qq_zero hP hn hne h1
    have h3 : qq (fun y => ι (f y)) = ι (qq f) := by simp [qq, q6, e2]
    rw [h3] at h2
    exact (map_eq_zero ι).1 h2
  apply hφ1
  rw [hl]
  -- compare with the value of the functional
  have s1 : ∑ y, f y = 0 := sum_link G.inv G.ne f hf.1
  have s2 : ∑ y, l y * t y = ∑ y, l y + ∑ y, f y * par y.2 := by
    have : ∑ y, l y * par (τ y).2 = ∑ y, l (τ y) * par y.2 := by
      rw [← reidx]
      exact Finset.sum_congr rfl fun y _ => by rw [G.inv]
    simp only [t, f, mul_add, add_mul, Finset.sum_add_distrib, mul_one, this]
    ring
  have s3 : ∑ h, e2 (fun i => f (h, i)) = ∑ y, l y := by
    apply dbl_inj
    rw [dbl_sum, dbl_sum]
    obtain ⟨L, hL⟩ := sum_pairs (M := ZMod 4) G.inv G.ne
    rw [hL]
    have h1 : ∑ x ∈ L, (dbl (l x) + dbl (l (τ x))) = ∑ x ∈ L, (lft (f x) + lft (f (τ x))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [f]; rw [G.inv, lft_add]
    rw [h1, ← hL fun x => lft (f x), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    have h2 := hf.2.2 h trivial
    rw [Fin.sum_univ_six] at h2 ⊢
    exact lft_e2 _ _ _ _ _ _ h2
  have s4 : ∀ h, f (h, 0) * f (h, 0) + f (h, 2) * f (h, 2) + f (h, 4) * f (h, 4)
      = ∑ i, f (h, i) + ∑ i, f (h, i) * par i := by
    intro h
    simp only [Fin.sum_univ_six, par, Fin.isValue, Matrix.cons_val]
    generalize f (h, 0) = a; generalize f (h, 1) = b; generalize f (h, 2) = c
    generalize f (h, 3) = d; generalize f (h, 4) = e; generalize f (h, 5) = g
    revert a b c d e g; decide
  have s5 : qq f = ∑ y, l y + (∑ y, f y + ∑ y, f y * par y.2) := by
    unfold qq q6
    rw [Finset.sum_add_distrib, s3, Finset.sum_congr rfl fun h _ => s4 h, Finset.sum_add_distrib,
      Fintype.sum_prod_type (f := f), Fintype.sum_prod_type (f := fun y => f y * par y.2)]
  rw [s2]
  rw [s1, zero_add] at s5
  rw [← s5, hq]

end Girth6
