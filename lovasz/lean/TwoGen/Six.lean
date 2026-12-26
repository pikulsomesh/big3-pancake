import TwoGen.Half
import TwoGen.Even
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Two generators of order 6. The cosets of `⟨a⟩` and of `⟨b⟩` are hexagons, and every group
element is a link between two of them. -/

open Finset SimpleGraph Subgroup Girth6

namespace TwoGen

variable {G : Type*} [Group G] [Fintype G]

/-- The generators, indexed by the side. -/
def gen (a b : G) (s : Bool) : G := if s then b else a

/-- All hexagons. -/
abbrev Hx (a b : G) := Σ s : Bool, G ⧸ zpowers (gen a b s)

variable {a b : G} (h6 : ∀ s, orderOf (gen a b s) = 6)

/-- The group element at a position. -/
noncomputable def el (x : Hx a b × Fin 6) : G := ce (gen a b x.1.1) 6 (h6 x.1.1) (x.1.2, x.2)

/-- The position of a group element on a given side. -/
noncomputable def lift (s : Bool) (g : G) : Hx a b × Fin 6 :=
  (⟨s, ((ce (gen a b s) 6 (h6 s)).symm g).1⟩, ((ce (gen a b s) 6 (h6 s)).symm g).2)

lemma el_lift (s : Bool) (g : G) : el h6 (lift h6 s g) = g :=
  (ce (gen a b s) 6 (h6 s)).apply_symm_apply g

lemma lift_el (x : Hx a b × Fin 6) : lift h6 x.1.1 (el h6 x) = x := by
  obtain ⟨⟨s, q⟩, i⟩ := x
  simp [el, lift]

lemma lift_side (s : Bool) (g : G) : (lift h6 s g).1.1 = s := rfl

lemma ext_el {x y : Hx a b × Fin 6} (h1 : x.1.1 = y.1.1) (h2 : el h6 x = el h6 y) : x = y := by
  rw [← lift_el h6 x, ← lift_el h6 y, h1, h2]

/-- The other copy of the same group element. -/
noncomputable def lk (x : Hx a b × Fin 6) : Hx a b × Fin 6 := lift h6 (!x.1.1) (el h6 x)

lemma lk_side (x : Hx a b × Fin 6) : (lk h6 x).1.1 = !x.1.1 := rfl
lemma el_lk (x : Hx a b × Fin 6) : el h6 (lk h6 x) = el h6 x := el_lift h6 _ _

lemma nb_el (x y : Hx a b × Fin 6) : nb x y ↔ x.1.1 = y.1.1 ∧
    (el h6 y = el h6 x * gen a b x.1.1 ∨ el h6 x = el h6 y * gen a b x.1.1) := by
  obtain ⟨⟨s, q⟩, i⟩ := x
  obtain ⟨⟨s', q'⟩, j⟩ := y
  by_cases hs : s = s'
  · subst hs
    have := nb_ce (h6 s) (q, i) (q', j)
    simp only [nb, Sigma.mk.injEq, heq_eq_eq, true_and] at this ⊢
    exact this
  · simp [nb, hs]

/-- Multiplication on the left gives a symmetry. -/
lemma lsym [DecidableEq (Hx a b)] (u : G) : ∃ g : Sym (lk h6), ∀ x,
    (g.app x).1.1 = x.1.1 ∧ el h6 (g.app x) = u * el h6 x := by
  obtain ⟨g, hg⟩ := exists_sym (τ := lk h6) (fun x => lift h6 x.1.1 (u * el h6 x))
    (fun x y h => ext_el h6 (congrArg (fun z => z.1.1) h) (by
      have := congrArg (el h6) h
      simpa [el_lift] using this))
    (fun x => ext_el h6 rfl (by simp [el_lk, el_lift]))
    (fun x y h => by
      rw [nb_el h6] at *
      simpa [el_lift, lift_side, mul_assoc] using h)
  exact ⟨g, fun x => by rw [hg]; exact ⟨rfl, el_lift h6 _ _⟩⟩

/-- Hexagons on the same side are equivalent. -/
lemma side_trans [DecidableEq (Hx a b)] {h k : Hx a b} (hs : h.1 = k.1) :
    ∃ g : Sym (lk h6), g.σ h = k := by
  obtain ⟨g, hg⟩ := lsym h6 (el h6 (k, 0) * (el h6 (h, 0))⁻¹)
  refine ⟨g, congrArg Prod.fst (ext_el h6 (x := g.app (h, 0)) (y := (k, 0)) ((hg _).1.trans hs) ?_)⟩
  rw [(hg _).2, inv_mul_cancel_right]

omit [Fintype G] in
lemma gen_closure (hgen : closure {a, b} = ⊤) (s : Bool) :
    closure {gen a b s, gen a b (!s)} = ⊤ := by
  cases s
  · exact hgen
  · rw [Set.pair_comm]; exact hgen

/-- If the solutions are constant on one hexagon, they are constant on all. -/
lemma act_all [DecidableEq (Hx a b)] (k : Hx a b)
    (hk : ∀ Q ∈ GSol (lk h6), ¬ NC (Q k)) : ∀ Q ∈ GSol (lk h6), ∀ h, ¬ NC (Q h) := by
  classical
  intro Q hQ
  have : Finite (Hx a b) := inferInstance
  have h1 : ∀ h : Hx a b, h.1 = k.1 → ¬ NC (Q h) := by
    intro h hs hn
    obtain ⟨g, hg⟩ := side_trans h6 hs
    refine hk _ (g.act_mem hQ) ?_
    rw [← hg]; exact g.act_nc.2 hn
  obtain ⟨s, q₀⟩ := k
  intro h
  by_cases hs : h.1 = s
  · exact h1 h hs
  have hs' : h.1 = !s := by revert hs; cases h.1 <;> cases s <;> simp
  obtain ⟨s', q⟩ := h
  subst hs'
  clear hs hk
  -- the field with weights on one side only
  let H' := G ⧸ zpowers (gen a b (!s))
  have : Fintype H' := Fintype.ofFinite _
  let K := Rat2 (H' × Bool)
  let L := Rat2 (Hx a b × Bool)
  let ι : K →+* L := ren (fun y => ((⟨!s, y.1⟩ : Hx a b), y.2)) fun x y e => by
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
    exact Prod.ext e.1 e.2
  let _ : Algebra K L := ι.toAlgebra
  have hu : ∀ q : H', ι (gu q) = gu (⟨!s, q⟩ : Hx a b) := fun q => ren_var _ _ _
  have hv : ∀ q : H', ι (gv q) = gv (⟨!s, q⟩ : Hx a b) := fun q => ren_var _ _ _
  let f : G → L := fun g => val gu gv Q (lift h6 (!s) g)
  have hf : ∀ g, f (g * gen a b s) = f g := by
    have e : ∀ g, f g = val gu gv Q (lift h6 s g) := by
      intro g
      have h2 := hQ (lift h6 s g)
      have h3 : lk h6 (lift h6 s g) = lift h6 (!s) g := ext_el h6 rfl (by rw [el_lk, el_lift, el_lift])
      rw [h3] at h2
      exact h2
    intro g
    rw [e, e]
    refine of_coset_const (h6 s) (f := fun g => val gu gv Q (lift h6 s g)) (fun q i => ?_) g
    have h4 : ∀ i, lift h6 s (ce (gen a b s) 6 (h6 s) (q, i)) = ((⟨s, q⟩ : Hx a b), i) := fun i => by
      simp [lift]
    simp only [h4]
    rw [val_of_const (h1 ⟨s, q⟩ rfl), val_of_const (h1 ⟨s, q⟩ rfl)]
  have key : ∀ (l : Module.Dual K L) (x y : Fin 3),
      l (Q ⟨!s, q⟩ x) = l (Q ⟨!s, q⟩ y) := by
    intro l x y
    let P : H' → Fin 3 → K := fun q z => l (Q ⟨!s, q⟩ z)
    have hl : ∀ (c : K) (z : L), l (ι c * z) = c * l z := fun c z => l.map_smul c z
    have hP : ∀ g, val gu gv P ((ce (gen a b (!s)) 6 (h6 (!s))).symm g) = l (f g) := by
      intro g
      change Girth6.val _ _ _ _ = l (Girth6.val _ _ _ _)
      simp only [Girth6.val, P, lift]
      rw [map_add, ← hu, ← hv, hl, hl]
    have h5 := half_const (h6 (!s)) (r := 3) (h6 s) (by norm_num) (P := P)
      (fun g => by rw [hP, hP, hf]) q
    by_contra h7
    exact h5 (nc_of_ne h7)
  intro hn
  obtain ⟨x, y, hxy⟩ := (Sym.nc_iff _).1 hn
  apply hxy
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro l
  rw [map_sub, key l x y, sub_self]

/-- The graph on the copies. -/
def Up : SimpleGraph (Hx a b × Fin 6) where
  Adj x y := y = lk h6 x ∨ nb x y
  symm := ⟨by
    rintro x y (rfl | h)
    · left; exact ext_el h6 (by simp [lk_side]) (by simp [el_lk])
    · right; exact nb_symm h⟩
  loopless := ⟨by
    rintro x (h | h)
    · have := congrArg (fun z => z.1.1) h
      simp [lk_side] at this
    · exact nb_ne h rfl⟩

lemma lift_mul_adj (s : Bool) (g : G) :
    nb (lift h6 s g) (lift h6 s (g * gen a b s)) := by
  rw [nb_el h6]
  exact ⟨rfl, Or.inl (by simp [el_lift, lift_side])⟩

lemma Up_conn (hgen : closure {a, b} = ⊤) : (Up h6).Connected := by
  have h0 : ∀ s g, (Up h6).Adj (lift h6 s g) (lift h6 (!s) g) := fun s g =>
    Or.inl (ext_el h6 rfl (by rw [el_lk, el_lift, el_lift]))
  have : Nonempty (Hx a b × Fin 6) := ⟨lift h6 true 1⟩
  refine ⟨fun x y => ?_⟩
  have h1 : ∀ s, ∀ g, (Up h6).Reachable x (lift h6 s g) = (Up h6).Reachable x (lift h6 true g) := by
    intro s g
    cases s
    · exact propext ⟨fun h => h.trans (h0 false g).reachable, fun h => h.trans (h0 true g).reachable⟩
    · rfl
  have h2 : ∀ s g, (Up h6).Reachable x (lift h6 true (g * gen a b s))
      = (Up h6).Reachable x (lift h6 true g) := by
    intro s g
    rw [← h1 s, ← h1 s]
    have h3 : (Up h6).Adj (lift h6 s g) (lift h6 s (g * gen a b s)) := Or.inr (lift_mul_adj h6 s g)
    exact propext ⟨fun h => h.trans h3.symm.reachable, fun h => h.trans h3.reachable⟩
  have h4 := const_of_gen hgen (f := fun g => (Up h6).Reachable x (lift h6 true g)) (h2 false) (h2 true) (el h6 y) (el h6 x)
  rw [← lift_el h6 y, h1, h4, ← h1 x.1.1, lift_el]

lemma good [DecidableEq (Hx a b)] [Fintype (Hx a b)] (hgen : closure {a, b} = ⊤) :
    Good (lk h6) where
  inv x := ext_el h6 (by simp [lk_side]) (by simp [el_lk])
  ne x h := by
    have := congrArg (fun z => z.1.1) h
    simp [lk_side] at this
  rot h := by
    obtain ⟨g, hg⟩ := lsym h6 (h.2.out * gen a b h.1 ^ 2 * h.2.out⁻¹)
    refine ⟨g, rot_of_add_two g h fun i => ext_el h6 (hg _).1 ?_⟩
    rw [(hg _).2]
    change _ * ce _ 6 _ (h.2, i) = ce _ 6 _ (h.2, i + 2)
    rw [ce_add, ce_apply]
    change _ = _ * gen a b h.1 ^ 2
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← pow_add, ← pow_add, add_comm]
  conn := conn_of (Up_conn h6 hgen) fun _ _ => Iff.rfl
  trans x y := by
    obtain ⟨g, hg⟩ := lsym h6 (el h6 y * (el h6 x)⁻¹)
    have h1 : el h6 (g.app x) = el h6 y := by rw [(hg x).2, inv_mul_cancel_right]
    refine ⟨g, ?_⟩
    by_cases h2 : x.1.1 = y.1.1
    · exact Or.inl (ext_el h6 ((hg x).1.trans h2) h1)
    · refine Or.inr (ext_el h6 ((hg x).1.trans ?_) (h1.trans (el_lk h6 y).symm))
      rw [lk_side]; revert h2; cases x.1.1 <;> cases y.1.1 <;> simp
  hex := Or.inr (Or.inr (act_all h6))

/-! ### Back to the group -/

/-- The chosen neighbour on one side. -/
noncomputable def pt (c : Hx a b → Bool) (s : Bool) (g : G) : G := el h6 (mate c (lift h6 s g))

lemma lift_pt (c : Hx a b → Bool) (s : Bool) (g : G) :
    lift h6 s (pt h6 c s g) = mate c (lift h6 s g) := ext_el h6 rfl (by rw [el_lift]; rfl)

lemma pt_pt (c : Hx a b → Bool) (s : Bool) (g : G) : pt h6 c s (pt h6 c s g) = g := by
  rw [pt, lift_pt, mate_mate, el_lift]

lemma pt_adj (c : Hx a b → Bool) (s : Bool) (g : G) :
    pt h6 c s g = g * gen a b s ∨ g = pt h6 c s g * gen a b s := by
  have := ((nb_el h6 _ _).1 (nb_mate c (lift h6 s g))).2
  rwa [el_lift] at this

lemma pairing (c : Hx a b → Bool) : Pairing a b (pt h6 c false) (pt h6 c true) :=
  ⟨pt_pt h6 c false, pt_pt h6 c true, pt_adj h6 c false, pt_adj h6 c true⟩

lemma reach (c : Hx a b → Bool) (inv : ∀ x, lk h6 (lk h6 x) = x) (ne : ∀ x, lk h6 x ≠ x)
    (ha : a ≠ 1) (hb : b ≠ 1) {x y : Hx a b × Fin 6} (h : (fac inv ne c).Reachable x y) :
    ((pairing h6 c).fac ha hb).Reachable (el h6 x) (el h6 y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy _ ih =>
    refine Reachable.trans ?_ ih
    rcases hxy with rfl | rfl
    · rw [el_lk]
    · have h1 : el h6 (mate c x) = pt h6 c x.1.1 (el h6 x) := by rw [pt, lift_el]
      rw [h1]
      refine Adj.reachable ?_
      cases x.1.1
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- A two-colouring of the copies gives one of the Cayley graph. -/
lemma bip (h : (Up h6).IsBipartite) : (mulCayley ({a, b} : Set G)).IsBipartite := by
  obtain ⟨κ⟩ := h
  have two : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x = z := by decide
  have h0 : ∀ g, κ (lift h6 false g) ≠ κ (lift h6 true g) := fun g =>
    κ.valid (Or.inl (ext_el h6 rfl (by rw [el_lk, el_lift, el_lift])))
  have h1 : ∀ s g, κ (lift h6 false g) ≠ κ (lift h6 false (g * gen a b s)) := by
    intro s g
    have h2 : κ (lift h6 s g) ≠ κ (lift h6 s (g * gen a b s)) := κ.valid (Or.inr (lift_mul_adj h6 s g))
    cases s
    · exact h2
    · intro h3
      have e1 := h0 g
      have e2 := h0 (g * gen a b true)
      have := two _ _ _ e1 h2
      exact e2 (h3.symm.trans this)
  refine ⟨Coloring.mk (fun g => κ (lift h6 false g)) ?_⟩
  intro x y hxy
  obtain ⟨-, k, hk, h⟩ := (mulCayley_adj' _ _ _).1 hxy
  obtain ⟨s, rfl⟩ : ∃ s, k = gen a b s := by
    rcases hk with rfl | hk
    · exact ⟨false, rfl⟩
    · exact ⟨true, hk⟩
  rcases h with rfl | rfl
  · exact h1 s x
  · exact (h1 s y).symm

omit [Fintype G] in
lemma six_side {a b : G} (ha : orderOf a = 6) (hb : orderOf b = 6) :
    ∀ s, orderOf (gen a b s) = 6 := by
  intro s; cases s
  exacts [ha, hb]

/-- **Two generators of order 6, cycle.** If the Cayley graph is not bipartite, it has a Hamilton
cycle. -/
theorem hamilton_six_six [DecidableEq G] (a b : G) (ha : orderOf a = 6) (hb : orderOf b = 6)
    (hgen : closure {a, b} = ⊤) (h1 : a ≠ b) (h2 : a * b ≠ 1)
    (hn : ¬ (mulCayley ({a, b} : Set G)).IsBipartite) :
    ∃ v, ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  classical
  have h6 := six_side ha hb
  have : Fintype (Hx a b) := Fintype.ofFinite _
  have ha1 : a ≠ 1 := by rintro rfl; simp at ha
  have hb1 : b ≠ 1 := by rintro rfl; simp at hb
  have hG := good h6 hgen
  obtain ⟨c, hc⟩ := core_factor_one (Up h6) (Up_conn h6 hgen) hG (fun _ _ => Iff.rfl)
    fun h => hn (bip h6 h)
  refine (pairing h6 c).cycle ha1 hb1 h1 h2 fun x y => ?_
  have := reach h6 c hG.inv hG.ne ha1 hb1 (hc (lift h6 true x) (lift h6 true y))
  rwa [el_lift, el_lift] at this

/-- **Two generators of order 6, path.** The Cayley graph always has a Hamilton path. -/
theorem path_six_six [DecidableEq G] (a b : G) (ha : orderOf a = 6) (hb : orderOf b = 6)
    (hgen : closure {a, b} = ⊤) (h1 : a ≠ b) (h2 : a * b ≠ 1) :
    ∃ v w, ∃ p : (mulCayley ({a, b} : Set G)).Walk v w, p.IsHamiltonian := by
  classical
  have h6 := six_side ha hb
  have : Fintype (Hx a b) := Fintype.ofFinite _
  have ha1 : a ≠ 1 := by rintro rfl; simp at ha
  have hb1 : b ≠ 1 := by rintro rfl; simp at hb
  have hG := good h6 hgen
  obtain ⟨c, hc⟩ := core_factor (Up h6) (Up_conn h6 hgen) hG fun _ _ => Iff.rfl
  let A := (pairing h6 c).fac ha1 hb1
  have h3 : ∀ x y z, A.Reachable x y ∨ A.Reachable x z ∨ A.Reachable y z := by
    intro x y z
    have key : ∀ x y, (Girth6.fac hG.inv hG.ne c).Reachable (lift h6 true x) (lift h6 true y) →
        A.Reachable x y := fun x y h => by
      have := reach h6 c hG.inv hG.ne ha1 hb1 h
      rwa [el_lift, el_lift] at this
    exact (hc (lift h6 true x) (lift h6 true y) (lift h6 true z)).imp (key _ _)
      (Or.imp (key _ _) (key _ _))
  obtain ⟨f1, f2, f3⟩ := (pairing h6 c).facts ha1 hb1 h1 h2
  by_cases hall : ∀ w, A.Reachable 1 w
  · obtain ⟨p, hp⟩ := ham_cycle f1 f2 f3 1 hall
    refine ⟨_, _, p.tail, fun z => ?_⟩
    obtain ⟨p1, p2⟩ := tail_support hp.isCycle
    exact List.count_eq_one_of_mem p1 ((p2 z).2 (hp.mem_support z))
  · push Not at hall
    obtain ⟨w, hw⟩ := hall
    exact ham_path f1 f2 f3 hw (fun x => (h3 1 w x).resolve_left hw) (cay_conn hgen)

end TwoGen
