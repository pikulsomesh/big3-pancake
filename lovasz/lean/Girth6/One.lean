import Girth6.Span

/-! If the generic system has a nonconstant solution then all hexagons lie in one block. -/

open Finset Module

namespace Girth6

variable {H : Type*} [DecidableEq H] [Fintype H] {τ : H × Fin 6 → H × Fin 6}

/-- Some colouring of the blocks gives different colours to the ends of at least half of the links,
if no link joins two hexagons of the same block. -/
lemma exists_colouring {B : Type*} [Fintype B] [DecidableEq B] (bl : H → B)
    (h : ∀ x : H × Fin 6, bl x.1 ≠ bl (τ x).1) :
    ∃ red : B → Bool, 3 * Fintype.card H
      ≤ (univ.filter fun x : H × Fin 6 => red (bl x.1) ≠ red (bl (τ x).1)).card := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ x : H × Fin 6, 2 * (univ.filter fun red : B → Bool =>
      red (bl x.1) ≠ red (bl (τ x).1)).card = Fintype.card (B → Bool) := by
    intro x
    have h2 : (univ.filter fun red : B → Bool => red (bl x.1) ≠ red (bl (τ x).1)).card
        = (univ.filter fun red : B → Bool => ¬ red (bl x.1) ≠ red (bl (τ x).1)).card := by
      refine Finset.card_bij (fun red _ => Function.update red (bl x.1) (!red (bl x.1))) ?_ ?_ ?_
      · intro red hr
        simp only [mem_filter, mem_univ, true_and] at *
        rw [Function.update_self, Function.update_of_ne (h x).symm]
        cases h3 : red (bl x.1) <;> cases h4 : red (bl (τ x).1) <;> simp_all
      · intro r _ r' _ hrr
        funext b
        have := congrFun hrr b
        by_cases hb : b = bl x.1
        · subst hb; simpa using this
        · simpa [Function.update_of_ne hb] using this
      · intro r hr
        refine ⟨Function.update r (bl x.1) (!r (bl x.1)), ?_, by simp⟩
        simp only [mem_filter, mem_univ, true_and] at *
        rw [Function.update_self, Function.update_of_ne (h x).symm]
        cases h3 : r (bl x.1) <;> cases h4 : r (bl (τ x).1) <;> simp_all
    have h3 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (B → Bool)))
      (fun red => red (bl x.1) ≠ red (bl (τ x).1))
    rw [Finset.card_univ] at h3
    omega
  have h2 : ∑ red : B → Bool, 2 * (univ.filter fun x : H × Fin 6 =>
      red (bl x.1) ≠ red (bl (τ x).1)).card = Fintype.card (H × Fin 6) * Fintype.card (B → Bool) := by
    rw [← Finset.mul_sum]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.card_univ (α := H × Fin 6), ← smul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← h1 x, Finset.card_filter]
  have h3 : ∑ red : B → Bool, 2 * (univ.filter fun x : H × Fin 6 =>
      red (bl x.1) ≠ red (bl (τ x).1)).card < ∑ _red : B → Bool, 6 * Fintype.card H :=
    Finset.sum_lt_sum_of_nonempty ⟨fun _ => true, mem_univ _⟩ fun red _ => by
      have := hcon red; omega
  rw [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin] at h3
  apply lt_irrefl _ (lt_of_lt_of_eq h3 _)
  ring

/-- Six leaving link ends for each one-coloured component. -/
lemma Good.six_components (G : Good τ) (red : H → Prop) [DecidablePred red]
    (hpos : ∃ x : H × Fin 6, ¬ (red x.1 ↔ red (τ x).1)) :
    6 * Fintype.card (mono τ red).ConnectedComponent
      ≤ (univ.filter fun x : H × Fin 6 => ¬ (red x.1 ↔ red (τ x).1)).card := by
  classical
  let Γ := mono τ red
  have hcol : ∀ h k, Γ.Reachable h k → (red h ↔ red k) := by
    intro h k hhk
    obtain ⟨w⟩ := hhk
    induction w with
    | nil => exact Iff.rfl
    | cons hadj _ ih =>
      refine Iff.trans ?_ ih
      rcases hadj.2 with h | h
      · exact h.1
      · exact h.1.symm
  let S : Γ.ConnectedComponent → Finset H := fun c => univ.filter fun h => Γ.connectedComponentMk h = c
  have h1 : ∀ c, 6 ≤ dl τ (S c) := by
    intro c
    refine G.six_le ?_ ?_
    · induction c using SimpleGraph.ConnectedComponent.ind with
      | h v => exact ⟨v, by simp [S]⟩
    · intro hu
      obtain ⟨x, hx⟩ := hpos
      have a1 : x.1 ∈ S c := hu ▸ mem_univ _
      have a2 : (τ x).1 ∈ S c := hu ▸ mem_univ _
      simp only [S, mem_filter, mem_univ, true_and] at a1 a2
      exact hx (hcol _ _ (SimpleGraph.ConnectedComponent.exact (a1.trans a2.symm)))
  have h2 : ∑ c, dl τ (S c)
      ≤ (univ.filter fun x : H × Fin 6 => ¬ (red x.1 ↔ red (τ x).1)).card := by
    unfold dl
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro x hx
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, S] at hx ⊢
      obtain ⟨c, hc1, hc2⟩ := hx
      intro hsame
      apply hc2
      rw [← hc1]
      by_cases he : x.1 = (τ x).1
      · rw [← he]
      · have hadj : Γ.Adj x.1 (τ x).1 := ⟨he, Or.inl ⟨hsame, x.2, rfl⟩⟩
        exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
    · intro c _ c' _ hcc
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_filter, mem_univ, true_and, S] at hx hx'
      exact hcc (hx.1.symm.trans hx'.1)
  have h3 : ∑ _c : Γ.ConnectedComponent, 6 ≤ ∑ c, dl τ (S c) := Finset.sum_le_sum fun c _ => h1 c
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
  have h4 : Fintype.card Γ.ConnectedComponent
      = @Fintype.card (mono τ red).ConnectedComponent _ := by
    apply Fintype.card_congr'; rfl
  omega

/-- Link ends counted by the colours of the two hexagons. -/
lemma rr_count (inv : ∀ x, τ (τ x) = x) (red : H → Prop) [DecidablePred red] :
    2 * rr τ red + (univ.filter fun x : H × Fin 6 => ¬ (red x.1 ↔ red (τ x).1)).card
      = 12 * (univ.filter red).card := by
  classical
  have e1 : (univ.filter fun x : H × Fin 6 => red x.1).card = 6 * (univ.filter red).card := by
    have : (univ.filter fun x : H × Fin 6 => red x.1) = (univ.filter red) ×ˢ (univ : Finset (Fin 6)) := by
      ext x; simp
    rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have e2 := Finset.card_filter_add_card_filter_not (s := univ.filter fun x : H × Fin 6 => red x.1)
    (fun x => red (τ x).1)
  rw [Finset.filter_filter, Finset.filter_filter] at e2
  have e3 : (univ.filter fun x : H × Fin 6 => red x.1 ∧ ¬ red (τ x).1).card
      = (univ.filter fun x : H × Fin 6 => ¬ red x.1 ∧ red (τ x).1).card := by
    refine Finset.card_bij (fun x _ => τ x) ?_ ?_ ?_
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at *
      rw [inv]; exact hx.symm
    · intro x _ y _ h; rw [← inv x, h, inv]
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at *
      exact ⟨τ x, by rw [inv]; exact hx.symm, inv x⟩
  have e4 : (univ.filter fun x : H × Fin 6 => ¬ (red x.1 ↔ red (τ x).1)).card
      = (univ.filter fun x : H × Fin 6 => red x.1 ∧ ¬ red (τ x).1).card
        + (univ.filter fun x : H × Fin 6 => ¬ red x.1 ∧ red (τ x).1).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
    · rw [Finset.disjoint_left]; intro x hx hx'
      simp only [mem_filter, mem_univ, true_and] at hx hx'
      exact hx'.1 hx.1
  have e5 : rr τ red = (univ.filter fun x : H × Fin 6 => red x.1 ∧ red (τ x).1).card := by
    unfold rr; congr
  omega

variable {P : H → Fin 3 → Rat2 (H × Bool)}

/-- All hexagons lie in one block. -/
theorem Good.one_block (G : Good τ) (hP : P ∈ GSol τ) (hn : ∀ h, NC (P h)) (h k : H) :
    Relation.ReflTransGen (Lk P) h k := by
  classical
  let S := blkS P fun h k => Lk.symm G.inv G.ne hP hn
  let B := Quotient S
  let bl : H → B := fun h => Quotient.mk S h
  haveI : Fintype B := Fintype.ofFinite _
  have hB : BlockMap P B bl := ⟨Quotient.mk_surjective, fun h k => ⟨fun e => Quotient.exact e,
    fun e => Quotient.sound e⟩⟩
  have hne : Nonempty H := ⟨h⟩
  have hcard : 0 < Fintype.card H := Fintype.card_pos
  -- some link joins two hexagons of the same block
  have hex : ∃ x : H × Fin 6, bl x.1 = bl (τ x).1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨red, hred⟩ := exists_colouring bl hcon
    let rd : H → Prop := fun h => red (bl h) = true
    have hcut : (univ.filter fun x : H × Fin 6 => red (bl x.1) ≠ red (bl (τ x).1))
        = univ.filter fun x : H × Fin 6 => ¬ (rd x.1 ↔ rd (τ x).1) := by
      ext x; simp only [mem_filter, mem_univ, true_and, rd]
      cases red (bl x.1) <;> cases red (bl (τ x).1) <;> simp
    rw [hcut] at hred
    have hpos : ∃ x : H × Fin 6, ¬ (rd x.1 ↔ rd (τ x).1) := by
      have : 0 < (univ.filter fun x : H × Fin 6 => ¬ (rd x.1 ↔ rd (τ x).1)).card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.1 this
      exact ⟨x, (mem_filter.1 hx).2⟩
    have c1 := G.six_components rd hpos
    have c2 := rr_count G.inv rd
    have c3 := finrank_AT_le (Rat2 (Bool × H × Bool)) G.inv G.ne rd
    have c4 := main_count hB G hP hn hne (fun b => red b = true)
    have c5 := hB.card G.toRot hP hn
    have c6 : (@Finset.filter _ rd (fun _ => Classical.propDecidable _) univ).card
        = (univ.filter rd).card := by congr
    rw [c6] at c3
    change 2 * (univ.filter rd).card + 1 ≤ _ + finrank _ (AT _ τ rd) at c4
    omega
  obtain ⟨x, hx⟩ := hex
  have hall : ∀ y : H × Fin 6, bl y.1 = bl (τ y).1 := by
    intro y
    obtain ⟨g, hg⟩ := G.trans x y
    have h1 : bl (g.app x).1 = bl (τ (g.app x)).1 := by
      rw [g.app_comm, hB.iff]
      rw [hB.iff] at hx
      exact Relation.ReflTransGen.lift g.σ (fun a b hab => g.lk_act G.inv G.ne hP hn hab) _ _ hx
    rcases hg with hg | hg
    · rwa [hg] at h1
    · rw [hg, G.inv] at h1; exact h1.symm
  have := G.conn (univ.filter fun k => bl k = bl h) ⟨h, by simp⟩ fun y hy => by
    simp only [mem_filter, mem_univ, true_and] at *
    rw [← hall]; exact hy
  have hk : k ∈ univ.filter fun k => bl k = bl h := by rw [this]; exact mem_univ k
  exact (hB.iff h k).1 ((mem_filter.1 hk).2).symm

lemma gu_add_gv_ne (h : H) : (gu h + gv h : Rat2 (H × Bool)) ≠ 0 := var_add_ne (by simp)

lemma val_of_const {Q : H → Fin 3 → Rat2 (H × Bool)} {h : H} (hQ : ¬ NC (Q h)) (i : Fin 6) :
    val gu gv Q (h, i) = (gu h + gv h) * Q h 0 := by
  rw [Sym.nc_iff] at hQ
  push Not at hQ
  simp only [val]
  rw [hQ (sa i) 0, hQ (sb i) 0]; ring

/-- A solution that is constant on every hexagon and vanishes at one vertex is zero. -/
lemma Good.eq_zero (G : Good τ) {Q : H → Fin 3 → Rat2 (H × Bool)} (hQ : Q ∈ GSol τ)
    (hc : ∀ h, ¬ NC (Q h)) (h₀ : H) (h0 : val gu gv Q (h₀, 0) = 0) : Q = 0 := by
  classical
  have h1 := G.conn (univ.filter fun h => val gu gv Q (h, 0) = 0) ⟨h₀, by simp [h0]⟩ (by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at *
    have := hQ x
    obtain ⟨h, i⟩ := x
    rw [val_of_const (hc _) i, ← val_of_const (hc _) 0, hx] at this
    rw [← this]
    exact (val_of_const (hc _) 0).trans (val_of_const (hc _) (τ (h, i)).2).symm)
  funext h x
  have h2 : h ∈ univ.filter fun h => val gu gv Q (h, 0) = 0 := by
    rw [h1]; exact mem_univ h
  rw [mem_filter, val_of_const (hc h)] at h2
  have h3 := (mul_eq_zero.1 h2.2).resolve_left (gu_add_gv_ne h)
  have h4 := hc h
  rw [Sym.nc_iff] at h4
  push Not at h4
  rw [h4 x 0, h3]; rfl

/-- If the solution space has dimension at least two, some solution is not constant on any
hexagon. -/
theorem Good.exists_nc (G : Good τ) (hne : Nonempty H) (h2 : 2 ≤ finrank (Rat2 (H × Bool)) (GSol τ)) :
    ∃ P ∈ GSol τ, ∀ h, NC (P h) := by
  classical
  let F := Rat2 (H × Bool)
  obtain ⟨h₀⟩ := hne
  -- one solution that is not constant on some hexagon
  have h3 : ∃ P ∈ GSol τ, ∃ h, NC (P h) := by
    by_contra hcon
    push Not at hcon
    let f : GSol τ →ₗ[F] F :=
      { toFun := fun Q => val gu gv Q.1 (h₀, 0)
        map_add' := fun Q Q' => by simp only [val, Submodule.coe_add, Pi.add_apply]; ring
        map_smul' := fun c Q => by
          simp only [val, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro Q hQ
      exact Subtype.ext (G.eq_zero Q.2 (hcon _ Q.2) h₀ hQ)
    have := LinearMap.finrank_le_finrank_of_injective hf
    rw [finrank_self] at this
    change finrank (Rat2 (H × Bool)) (GSol τ) ≤ 1 at this
    omega
  obtain ⟨P, hP, h, hh⟩ := h3
  let N : H → Submodule F (GSol τ) := fun k =>
    { carrier := {Q | ¬ NC (Q.1 k)}
      zero_mem' := by simp [NC]
      add_mem' := by
        intro Q Q' hQ hQ'
        simp only [NC, Set.mem_setOf_eq, not_or, not_not, Submodule.coe_add, Pi.add_apply] at *
        exact ⟨by linear_combination hQ.1 + hQ'.1, by linear_combination hQ.2 + hQ'.2⟩
      smul_mem' := by
        intro c Q hQ
        simp only [NC, Set.mem_setOf_eq, not_or, not_not, Submodule.coe_smul, Pi.smul_apply,
          smul_eq_mul] at *
        exact ⟨by linear_combination c * hQ.1, by linear_combination c * hQ.2⟩ }
  have hN : ∀ k, N k ≠ ⊤ := by
    intro k hk
    have key : ∀ (g : Sym τ) (m : H), NC (P m) → g.σ m ≠ k := by
      rintro g m hm rfl
      have h4 : (⟨g.act P, g.act_mem hP⟩ : GSol τ) ∈ N (g.σ m) := hk ▸ Submodule.mem_top
      exact h4 (g.act_nc.2 hm)
    rcases G.hex with htr | hdb | hact
    · obtain ⟨g, hg⟩ := htr h k
      exact key g h hh hg
    · -- some neighbour of `h` also has a solution that is not constant
      have h5 : ∃ i, NC (P (τ (h, i)).1) := by
        by_contra hcon
        push Not at hcon
        have h6 : ∀ i, val gu gv P (h, ma i) = val gu gv P (h, i) := by
          intro i
          have e : ∀ x : H × Fin 6, ¬ NC (P x.1) → val gu gv P x = (gu x.1 + gv x.1) * P x.1 0 :=
            fun x hx => val_of_const hx x.2
          rw [← hP (h, ma i), ← hP (h, i), e _ (hcon _), e _ (hcon _), hdb]
        have e0 := h6 0
        have e2 := h6 2
        simp only [val, ma, sa, sb, Fin.isValue, Matrix.cons_val] at e0 e2
        have hv : (gv h : F) ≠ 0 := by
          intro h0
          have := ne_zero_of_eval (A := H × Bool) (MvPolynomial.X (h, true)) (fun _ => 1) (by simp)
          exact this h0
        have q1 : P h 2 = P h 1 := mul_left_cancel₀ hv (add_left_cancel e0)
        have q2 : P h 0 = P h 2 := mul_left_cancel₀ hv (add_left_cancel e2)
        rcases hh with hh | hh
        · exact hh (by rw [q2, add_self])
        · exact hh (by rw [q1, add_self])
      obtain ⟨i, hi⟩ := h5
      obtain ⟨g, hg⟩ := G.trans (h, i) (k, 0)
      rcases hg with hg | hg
      · exact key g h hh (congrArg Prod.fst hg)
      · refine key g _ hi ?_
        have h7 := g.app_comm (h, i)
        rw [hg, G.inv] at h7
        exact (congrArg Prod.fst h7).symm
    · refine hact k (fun Q hQ => ?_) P hP h hh
      have h8 : (⟨Q, hQ⟩ : GSol τ) ∈ N k := hk ▸ Submodule.mem_top
      exact h8
  haveI : Nonempty (H × Bool) := ⟨(h₀, true)⟩
  by_contra hcon
  push Not at hcon
  have hcover : ⋃ k, (N k : Set (GSol τ)) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro Q
    obtain ⟨k, hk⟩ := hcon Q.1 Q.2
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  obtain ⟨k, hk⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcover
  exact hN k hk

/-- The dimension is at most two. -/
theorem Good.finrank_le_two (G : Good τ) (hP : P ∈ GSol τ) (hn : ∀ h, NC (P h)) (h₀ : H) :
    finrank (Rat2 (H × Bool)) (GSol τ) ≤ 2 := by
  let F := Rat2 (H × Bool)
  have hj : ∃ j : Fin 3, P h₀ j + P h₀ 2 ≠ 0 := (hn h₀).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  obtain ⟨j, hj⟩ := hj
  let f : GSol τ →ₗ[F] F × F :=
    { toFun := fun Q => (Q.1 h₀ j + Q.1 h₀ 2, val gu gv Q.1 (h₀, 0))
      map_add' := fun Q Q' => by
        simp only [val, Submodule.coe_add, Pi.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
        constructor <;> ring
      map_smul' := fun c Q => by
        simp only [val, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Prod.smul_mk, Prod.mk.injEq]
        constructor <;> ring }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨Q, hQ⟩ h0
    have e1 : Q h₀ j + Q h₀ 2 = 0 := congrArg Prod.fst h0
    have e2 : val gu gv Q (h₀, 0) = 0 := congrArg Prod.snd h0
    have e3 : ¬ NC (Q h₀) := by
      obtain ⟨c, hc⟩ := exists_scal (hn h₀) (dir_same G.inv G.ne hP hQ (hn h₀))
      have e4 := hc.diff j 2
      rw [e1] at e4
      have e5 := (mul_eq_zero.1 e4.symm).resolve_right hj
      intro hq
      exact hc.ne hq e5
    have e4 : ∀ k, ¬ NC (Q k) := by
      intro k
      have := G.one_block hP hn h₀ k
      induction this with
      | refl => exact e3
      | tail _ hl ih => exact const_of_lk G.inv G.ne hP hn hQ hl ih
    exact Subtype.ext (G.eq_zero hQ e4 h₀ e2)
  have := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_prod, finrank_self] at this
  exact this

end Girth6
