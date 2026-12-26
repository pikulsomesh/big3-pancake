import Girth6.Small
import Girth6.Dim

/-! The span of the shifted solutions, block by block, and the proof that there is one block. -/

open Finset Module

namespace Girth6

section Ka
variable {F : Type*} [Field F] [CharP F 2] {H : Type*}

/-- Make a function vanish at position 0 of each hexagon, by adding constants. -/
def ka : (H × Fin 6 → F) →ₗ[F] (H × Fin 6 → F) where
  toFun f x := f x + f (x.1, 0)
  map_add' f g := by funext x; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [CharP F 2] in
lemma ka_apply (f : H × Fin 6 → F) (x : H × Fin 6) : ka f x = f x + f (x.1, 0) := rfl

/-- `ka` does not change the pairing with a function of the given form. -/
lemma ka_pair (f : H × Fin 6 → F) (h : H) (u v : F) (q : Fin 3 → F) :
    ∑ i, ka f (h, i) * (u * q (sa i) + v * q (sb i))
      = ∑ i, f (h, i) * (u * q (sa i) + v * q (sb i)) := by
  simp only [ka_apply, Fin.sum_univ_six, sa, sb]
  simp only [Fin.isValue, Matrix.cons_val]
  linear_combination (f (h, 0) * (u + v) * (q 0 + q 1 + q 2)) * two0 (F := F)

lemma ka_sum (f : H × Fin 6 → F) (h : H) : ∑ i, ka f (h, i) = ∑ i, f (h, i) := by
  simp only [ka_apply, Fin.sum_univ_six]
  linear_combination 3 * f (h, 0) * two0 (F := F)

lemma Scal.diff {c : F} {p q : Fin 3 → F} (h : Scal c p q) (x y : Fin 3) :
    q x + q y = c * (p x + p y) := by
  have two := two0 (F := F)
  obtain ⟨h1, h2⟩ := h
  fin_cases x <;> fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (q 0 - c * p 0) * two
  · linear_combination h1 + h2 + (c * p 2 - q 2) * two
  · linear_combination h1
  · linear_combination h1 + h2 + (c * p 2 - q 2) * two
  · linear_combination (q 1 - c * p 1) * two
  · linear_combination h2
  · linear_combination h1
  · linear_combination h2
  · linear_combination (q 2 - c * p 2) * two

omit [CharP F 2] in
lemma finrank_eq_of_ker {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] (g : V →ₗ[F] W) :
    finrank F V = finrank F (LinearMap.range g) + finrank F (LinearMap.ker g) :=
  (LinearMap.finrank_range_add_finrank_ker g).symm

end Ka

variable {H : Type*} [DecidableEq H] [Fintype H] {τ : H × Fin 6 → H × Fin 6}

/-- The shifted solution as a function on link ends. -/
noncomputable def vl (P : H → Fin 3 → Rat2 (H × Bool)) (s : Finset H) (x : H × Fin 6) :
    Rat2 (Bool × H × Bool) :=
  val (fun h => sh s (gu h)) (fun h => sh s (gv h)) (shP s P) x

noncomputable def vec (P : H → Fin 3 → Rat2 (H × Bool)) (s : Finset H) :
    H × Fin 6 → Rat2 (Bool × H × Bool) := ka (vl P s)

lemma vec_pair (P : H → Fin 3 → Rat2 (H × Bool)) (s s' : Finset H) (h : H)
    (q : Fin 3 → Rat2 (Bool × H × Bool)) :
    ∑ i, vec P s (h, i) * (sh s' (gu h) * q (sa i) + sh s' (gv h) * q (sb i))
      = (if h ∈ symmDiff s s' then det2 h else 0) * br (shP s P h) q := by
  unfold vec
  rw [ka_pair, ← det_eq, ← hex_pair]
  rfl

lemma sh_gu {s s' : Finset H} {h : H} (hh : h ∈ s ↔ h ∈ s') : sh s (gu h) = sh s' (gu h) := by
  exact (ren_var _ _ _).trans (Eq.trans (by simp [hh]) (ren_var _ _ _).symm)

lemma sh_gv {s s' : Finset H} {h : H} (hh : h ∈ s ↔ h ∈ s') : sh s (gv h) = sh s' (gv h) := by
  exact (ren_var _ _ _).trans (Eq.trans (by simp [hh]) (ren_var _ _ _).symm)

lemma vec_scal {P : H → Fin 3 → Rat2 (H × Bool)} {s s' : Finset H} {h : H}
    (hh : h ∈ s ↔ h ∈ s') {c : Rat2 (Bool × H × Bool)} (hc : Scal c (shP s P h) (shP s' P h))
    (i : Fin 6) : vec P s' (h, i) = c * vec P s (h, i) := by
  have h1 := hc.diff (sa i) (sa 0)
  have h2 := hc.diff (sb i) (sb 0)
  simp only [vec, ka_apply, vl, val]
  rw [← sh_gu hh, ← sh_gv hh]
  linear_combination sh s (gu h) * h1 + sh s (gv h) * h2

lemma exists_vec_ne {P : H → Fin 3 → Rat2 (H × Bool)} (s : Finset H) {h : H} (hn : NC (P h)) :
    ∃ i, vec P s (h, i) ≠ 0 := by
  by_contra h0
  push Not at h0
  have h1 : ∀ q, br (shP s P h) q = 0 := fun q => by
    have := vec_pair P s (symmDiff s {h}) h q
    simp only [h0, zero_mul, Finset.sum_const_zero] at this
    rw [symmDiff_symmDiff_cancel_left, if_pos (Finset.mem_singleton_self h)] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (det2_ne h)
  rcases nc_shP (s := s).2 hn with h2 | h2
  · apply h2
    simpa [br] using h1 ![0, 1, 0]
  · apply h2
    simpa [br] using h1 ![1, 0, 0]

section Blocks
variable (P : H → Fin 3 → Rat2 (H × Bool))

/-- Blocks as an equivalence relation. -/
def blkS (hs : ∀ h k, Lk P h k → Lk P k h) : Setoid H where
  r := Relation.ReflTransGen (Lk P)
  iseqv := ⟨fun _ => .refl, fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h2 ih => exact (Relation.ReflTransGen.single (hs _ _ h2)).trans ih,
    fun h h' => h.trans h'⟩

variable {P}

/-- Data for the count: `bl` maps a hexagon to its block. -/
structure BlockMap (P : H → Fin 3 → Rat2 (H × Bool)) (B : Type*) (bl : H → B) : Prop where
  surj : Function.Surjective bl
  iff : ∀ h k, bl h = bl k ↔ Relation.ReflTransGen (Lk P) h k

variable {B : Type*} [Fintype B] {bl : H → B}

lemma BlockMap.closed (hB : BlockMap P B bl) (b : B) :
    ∀ h ∈ {h | bl h = b}, ∀ k, Lk P h k → k ∈ {h | bl h = b} := by
  rintro h rfl k hk
  exact ((hB.iff h k).2 (.single hk)).symm

lemma BlockMap.reach (hB : BlockMap P B bl) (h₀ : H) :
    ∀ k ∈ {h | bl h = bl h₀}, Relation.ReflTransGen (Lk P) h₀ k :=
  fun k hk => (hB.iff _ _).1 (Eq.symm hk)

lemma BlockMap.card (hB : BlockMap P B bl) (G : Rot τ) (hP : P ∈ GSol τ) (hn : ∀ h, NC (P h)) :
    4 * Fintype.card B ≤ Fintype.card H := by
  classical
  have h1 := Finset.card_eq_sum_card_fiberwise (f := bl) (s := univ) (t := univ)
    (fun _ _ => Finset.mem_coe.2 (mem_univ _))
  rw [Finset.card_univ] at h1
  rw [h1, mul_comm, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun b _ => ?_
  obtain ⟨h, rfl⟩ := hB.surj b
  refine (G.four_le hP hn h).trans (le_of_eq (congrArg _ ?_))
  ext k
  rw [mem_blk, ← hB.iff]
  simp [eq_comm]

open Classical in
/-- Restriction to one block. -/
noncomputable def rs (bl : H → B) (b : B) (f : H × Fin 6 → Rat2 (Bool × H × Bool)) :
    H × Fin 6 → Rat2 (Bool × H × Bool) := fun x => if bl x.1 = b then f x else 0

/-- The span of the shifted solutions, cut into blocks, over the red blocks. -/
noncomputable def ZT (P : H → Fin 3 → Rat2 (H × Bool)) (bl : H → B) (red : B → Prop) :
    Submodule (Rat2 (Bool × H × Bool)) (H × Fin 6 → Rat2 (Bool × H × Bool)) :=
  Submodule.span _ {f | ∃ b, red b ∧ ∃ s : Finset H, (∀ h ∈ s, bl h = b) ∧ f = rs bl b (vec P s)}

open Classical in
/-- Lower bound for the dimension: two for each red hexagon. -/
theorem le_finrank_ZT (hB : BlockMap P B bl) (G : Rot τ) (hP : P ∈ GSol τ) (hn : ∀ h, NC (P h))
    (red : B → Prop) :
    2 * (univ.filter fun h => red (bl h)).card ≤ finrank (Rat2 (Bool × H × Bool)) (ZT P bl red) := by
  let F := Rat2 (Bool × H × Bool)
  let e : Fin 2 → Fin 3 → F := ![![1, 0, 0], ![0, 1, 0]]
  let g : ZT P bl red →ₗ[F] ({h // red (bl h)} × Fin 2 → F) :=
    { toFun := fun f x => ∑ i, f.1 (x.1.1, i) * (sh ∅ (gu x.1.1) * e x.2 (sa i)
        + sh ∅ (gv x.1.1) * e x.2 (sb i))
      map_add' := fun f f' => by funext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext x
        change ∑ i, (c * f.1 (x.1.1, i)) * _ = c * ∑ i, _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _ }
  have hmem : ∀ b, red b → ∀ s : Finset H, (∀ h ∈ s, bl h = b) → rs bl b (vec P s) ∈ ZT P bl red :=
    fun b hb s hs => Submodule.subset_span ⟨b, hb, s, hs, rfl⟩
  have hg : ∀ b (hb : red b) (s : Finset H) (hs : ∀ h ∈ s, bl h = b) x,
      g ⟨_, hmem b hb s hs⟩ x
        = if x.1.1 ∈ s then det2 x.1.1 * br (shP s P x.1.1) (e x.2) else 0 := by
    intro b hb s hs x
    change ∑ i, rs bl b (vec P s) (x.1.1, i) * (sh ∅ (gu x.1.1) * e x.2 (sa i)
        + sh ∅ (gv x.1.1) * e x.2 (sb i)) = _
    have h0 : symmDiff s ∅ = s := by simp [symmDiff]
    by_cases h1 : bl x.1.1 = b
    · simp only [rs, h1, if_true]
      rw [vec_pair, h0]
      split_ifs <;> simp
    · simp only [rs, h1, if_false, zero_mul, Finset.sum_const_zero]
      rw [if_neg (fun h => h1 (hs _ h))]
  let m : ({b // red b} → F) →ₗ[F] ({h // red (bl h)} × Fin 2 → F) :=
    { toFun := fun c x => c ⟨bl x.1.1, x.1.2⟩ * (shP ∅ P x.1.1 (![0, 1] x.2) + shP ∅ P x.1.1 2)
      map_add' := fun c c' => by funext x; simp [add_mul]
      map_smul' := fun c c' => by funext x; simp [mul_assoc] }
  have hrank := ann_dim g m (by
    intro l hl
    let l' : H → Fin 3 → F := fun h =>
      if hh : red (bl h) then ![l (⟨h, hh⟩, 0), l (⟨h, hh⟩, 1), 0] else 0
    have key : ∀ b : {b // red b}, ∃ c, ∀ h, bl h = b.1 → Scal c (shP ∅ P h) (l' h) := by
      rintro ⟨b, hb⟩
      obtain ⟨h₀, rfl⟩ := hB.surj b
      refine block_ann G.inv G.ne hP hn (hB.closed (bl h₀)) (h₀ := h₀) rfl (hB.reach h₀) l' ?_
      intro h hh k hk
      have hs : ∀ x ∈ ({h, k} : Finset H), bl x = bl h₀ := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [hh, hk]
      have h1 := hl ⟨_, hmem _ hb {h, k} hs⟩
      rw [Fintype.sum_prod_type] at h1
      simp only [Fin.sum_univ_two] at h1
      have h2 : ∀ x : {h // red (bl h)}, (l (x, 0) * (if x.1 ∈ ({h, k} : Finset H) then
            det2 x.1 * br (shP {h, k} P x.1) (e 0) else 0)
          + l (x, 1) * (if x.1 ∈ ({h, k} : Finset H) then
            det2 x.1 * br (shP {h, k} P x.1) (e 1) else 0))
          = if x.1 ∈ ({h, k} : Finset H) then det2 x.1 * br (l' x.1) (shP {h, k} P x.1) else 0 := by
        rintro ⟨x, hx⟩
        by_cases hx' : x ∈ ({h, k} : Finset H)
        · simp only [hx', if_true, l', hx, dite_true, br, e]
          simp only [Fin.isValue, Matrix.cons_val]
          ring
        · simp only [hx', if_false]; ring
      refine Eq.trans ?_ ((Finset.sum_congr rfl fun x _ =>
        ((congrArg₂ (· + ·) (congrArg _ (hg _ hb _ hs (x, 0))) (congrArg _ (hg _ hb _ hs (x, 1)))).trans
          (h2 x)).symm).trans h1)
      symm
      refine Finset.sum_bij_ne_zero (fun x _ _ => x.1) ?_ ?_ ?_ ?_
      · intro x _ hx
        by_contra h0
        exact hx (if_neg h0)
      · intro x _ _ y _ _ hxy; exact Subtype.ext hxy
      · intro x hx hx'
        refine ⟨⟨x, by rw [hs x hx]; exact hb⟩, mem_univ _, ?_, rfl⟩
        change (if x ∈ _ then _ else _) ≠ _
        rwa [if_pos hx]
      · intro x _ hx
        have : x.1 ∈ ({h, k} : Finset H) := by
          by_contra h0
          exact hx (if_neg h0)
        rw [if_pos this]
    choose c hc using key
    refine ⟨c, ?_⟩
    funext ⟨⟨h, hh⟩, j⟩
    have h1 := hc ⟨bl h, hh⟩ h rfl
    change c ⟨bl h, hh⟩ * _ = _
    fin_cases j
    · have := h1.1
      simp only [l', hh, dite_true] at this
      simpa using this.symm
    · have := h1.2
      simp only [l', hh, dite_true] at this
      simpa using this.symm)
  -- the solutions themselves lie in the kernel
  have hker : Fintype.card {b // red b} ≤ finrank F (LinearMap.ker g) := by
    let w : {b // red b} → LinearMap.ker g := fun b =>
      ⟨⟨_, hmem b.1 b.2 ∅ (by simp)⟩, by
        rw [LinearMap.mem_ker]; funext x
        rw [hg b.1 b.2 ∅ (by simp)]; simp⟩
    have hw : LinearIndependent F w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc b
      obtain ⟨h, hh⟩ := hB.surj b.1
      obtain ⟨i, hi⟩ := exists_vec_ne ∅ (hn h)
      have h1 := congrFun (congrArg (fun z : LinearMap.ker g => z.1.1) hc) (h, i)
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul, w, rs] at h1
      rw [Finset.sum_eq_single b] at h1
      · rw [if_pos hh] at h1
        exact (mul_eq_zero.1 h1).resolve_right hi
      · intro b' _ hb'
        rw [if_neg (fun h => hb' (Subtype.ext (h.symm.trans hh))), mul_zero]
      · simp
    exact hw.fintype_card_le_finrank
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [Fintype.card_prod, Fintype.card_fin] at hrank
  have hc1 : Fintype.card {h // red (bl h)} = (univ.filter fun h => red (bl h)).card :=
    Fintype.card_subtype _
  change _ ≤ finrank F (ZT P bl red)
  omega

/-- Functions that agree along links, made to vanish at position 0. -/
noncomputable def La (τ : H × Fin 6 → H × Fin 6) :
    Submodule (Rat2 (Bool × H × Bool)) (H × Fin 6 → Rat2 (Bool × H × Bool)) :=
  Submodule.map ka
    { carrier := {f | ∀ x, f (τ x) = f x}
      zero_mem' := by simp
      add_mem' := fun h h' x => by simp [h x, h' x]
      smul_mem' := fun c f h x => by simp [h x] }

lemma vec_mem_La (hP : P ∈ GSol τ) (s : Finset H) : vec P s ∈ La τ :=
  ⟨vl P s, fun x => shP_mem hP s x, rfl⟩

/-- Combinations of the solution, one coefficient for each block. -/
noncomputable def mm (P : H → Fin 3 → Rat2 (H × Bool)) (bl : H → B) :
    (B → Rat2 (Bool × H × Bool)) →ₗ[Rat2 (Bool × H × Bool)]
      (H × Fin 6 → Rat2 (Bool × H × Bool)) where
  toFun c x := c (bl x.1) * vec P ∅ x
  map_add' c c' := by funext x; simp [add_mul]
  map_smul' c c' := by funext x; simp [mul_assoc]

theorem ZT_le (hB : BlockMap P B bl) (G : Rot τ) (hP : P ∈ GSol τ) (hn : ∀ h, NC (P h))
    (red : B → Prop) (L : Submodule (Rat2 (Bool × H × Bool)) (H × Fin 6 → Rat2 (Bool × H × Bool)))
    (hL : ∀ s, vec P s ∈ L) : ZT P bl red ≤ LinearMap.range (mm P bl) ⊔ L := by
  classical
  unfold ZT
  rw [Submodule.span_le]
  rintro _ ⟨b, -, s, hs, rfl⟩
  have key : ∀ b' : B, b' ≠ b → ∃ c, ∀ h, bl h = b' → Scal c (shP ∅ P h) (shP s P h) := by
    intro b' hb'
    obtain ⟨h₀, rfl⟩ := hB.surj b'
    exact block_scal G.inv G.ne hP hn (hB.closed (bl h₀)) (h₀ := h₀) rfl (hB.reach h₀) s
      fun m hm h => hb' (h.symm.trans (hs m hm))
  let c : B → Rat2 (Bool × H × Bool) := fun b' => if h : b' ≠ b then (key b' h).choose else 0
  have h1 : rs bl b (vec P s) = - mm P bl c + vec P s := by
    funext ⟨h, i⟩
    simp only [rs, Pi.add_apply, Pi.neg_apply]
    change _ = - (c (bl h) * vec P ∅ (h, i)) + _
    by_cases hb : bl h = b
    · simp [hb, c]
    · have h2 := (key (bl h) hb).choose_spec h rfl
      have h3 : h ∈ (∅ : Finset H) ↔ h ∈ s := by
        simp only [Finset.notMem_empty, false_iff]; exact fun h' => hb (hs h h')
      rw [if_neg hb, vec_scal h3 h2 i]
      simp [c, hb]
  rw [h1]
  exact Submodule.add_mem_sup (Submodule.neg_mem _ ⟨c, rfl⟩) (hL s)

/-- What lies in both is counted by functions on links. -/
theorem finrank_inf_le (hn : Nonempty H) (red : B → Prop) :
    finrank (Rat2 (Bool × H × Bool)) (ZT P bl red ⊓ La τ : Submodule _ _) + 1
      ≤ finrank (Rat2 (Bool × H × Bool)) (AT (Rat2 (Bool × H × Bool)) τ fun h => red (bl h)) := by
  let F := Rat2 (Bool × H × Bool)
  have h1 : ∀ z ∈ ZT P bl red, (∀ h, ∑ i, z (h, i) = 0) ∧ ∀ h, ¬ red (bl h) → ∀ i, z (h, i) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, s, -, rfl⟩ := hz
      constructor
      · intro h
        by_cases hh : bl h = b
        · simp only [rs, hh, if_true]
          have : ∑ i, vec P s (h, i) = ∑ i, vl P s (h, i) := ka_sum _ _
          rw [this]
          simp only [vl, val, Fin.sum_univ_six, sa, sb]
          simp only [Fin.isValue, Matrix.cons_val]
          linear_combination ((sh s (gu h) + sh s (gv h)) *
            (shP s P h 0 + shP s P h 1 + shP s P h 2)) * two0 (F := F)
        · simp [rs, hh]
      · intro h hh i
        simp only [rs]
        rw [if_neg]
        rintro rfl
        exact hh hb
    | zero => simp
    | add x y _ _ hx hy =>
      exact ⟨fun h => by simp [Finset.sum_add_distrib, hx.1 h, hy.1 h],
        fun h hh i => by simp [hx.2 h hh i, hy.2 h hh i]⟩
    | smul c x _ hx =>
      exact ⟨fun h => by simp [← Finset.mul_sum, hx.1 h], fun h hh i => by simp [hx.2 h hh i]⟩
  let A := AT F τ fun h => red (bl h)
  let ka' : A →ₗ[F] (H × Fin 6 → F) := ka.domRestrict A
  have h2 : ZT P bl red ⊓ La τ ≤ LinearMap.range ka' := by
    rintro _ ⟨hz, f, hf, rfl⟩
    obtain ⟨h3, h4⟩ := h1 _ hz
    refine ⟨⟨f, hf, ?_, ?_⟩, rfl⟩
    · intro h hh i
      exact eq_of_add (h4 h hh i)
    · intro h _
      rw [← ka_sum]; exact h3 h
  have h3 : 1 ≤ finrank F (LinearMap.ker ka') := by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨⟨fun _ => 1, fun _ => rfl, fun _ _ _ => rfl, fun h _ => ?_⟩, ?_⟩, ?_⟩
    · simp only [Fin.sum_univ_six]
      linear_combination 3 * two0 (F := F)
    · rw [LinearMap.mem_ker]; funext x
      exact add_self _
    · intro h
      obtain ⟨h0⟩ := hn
      have := congrFun (congrArg (fun z => z.1.1) h) (h0, 0)
      exact one_ne_zero this
  have h4 := LinearMap.finrank_range_add_finrank_ker ka'
  have h5 : finrank F (ZT P bl red ⊓ La τ : Submodule _ _) ≤ finrank F (LinearMap.range ka') :=
    Submodule.finrank_mono h2
  change finrank F (ZT P bl red ⊓ La τ : Submodule _ _) + 1 ≤ finrank F A
  omega

/-- The two bounds together. -/
theorem main_count (hB : BlockMap P B bl) (G : Good τ) (hP : P ∈ GSol τ) (hn : ∀ h, NC (P h))
    (hne : Nonempty H) (red : B → Prop) [DecidablePred fun h => red (bl h)] :
    2 * (univ.filter fun h => red (bl h)).card + 1 ≤ Fintype.card B
      + finrank (Rat2 (Bool × H × Bool)) (AT (Rat2 (Bool × H × Bool)) τ fun h => red (bl h)) := by
  have h1 := le_finrank_ZT hB G.toRot hP hn red
  have h2 := finrank_inf_le (P := P) (bl := bl) (τ := τ) hne red
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (ZT P bl red) (La τ)
  have h4 : ZT P bl red ⊔ La τ ≤ LinearMap.range (mm P bl) ⊔ La τ :=
    sup_le (ZT_le hB G.toRot hP hn red _ (vec_mem_La hP)) le_sup_right
  have h5 := Submodule.finrank_mono h4
  have h6 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range (mm P bl)) (La τ)
  have h7 := LinearMap.finrank_range_le (mm P bl)
  rw [finrank_fintype_fun_eq_card] at h7
  have h8 : (univ.filter fun h => red (bl h)).card
      = (@Finset.filter _ (fun h => red (bl h)) (fun _ => Classical.propDecidable _) univ).card := by
    congr
  omega

end Blocks

end Girth6
