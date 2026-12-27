import OrderFive.Big
import OrderSix.Lists

/-! A table of the cosets of `⟨b, c⟩` in a group shows that in every quotient the number of cosets
divides the number of rows. -/

noncomputable section

namespace OrderFive

open OrderSix PathTheorem

namespace Data
variable {A : Data} {R Q : List (List ℕ)}

/-- some letter leads from `x` to a smaller number -/
def downOk (A : Data) (x : ℕ) : Bool :=
  Nat.beq x 0 || (Nat.blt (A.go x 0) x || (Nat.blt (A.go x 1) x || Nat.blt (A.go x 2) x))

/-- the letter `g` as a permutation of the rows -/
def perm (h : A.Ok R Q) (g : Fin 3) : Equiv.Perm (Fin A.N) where
  toFun x := ⟨A.go x g, (h.inv' x x.2 g g.2).1⟩
  invFun x := ⟨A.go x g, (h.inv' x x.2 g g.2).1⟩
  left_inv x := Fin.ext (h.inv' x x.2 g g.2).2
  right_inv x := Fin.ext (h.inv' x x.2 g g.2).2

theorem index_dvd {G : Type*} [Group G] {a b c : G} (h : A.Ok R [[1], [2]]) (ha : a * a = 1) (hb : b * b = 1)
    (hc : c * c = 1) (hgen : Subgroup.closure {a, b, c} = ⊤) (hR : ∀ w ∈ R, ev a b c w = 1) (h0 : 0 < A.N)
    (hd : ∀ x < A.N, A.downOk x = true) : (Subgroup.closure {b, c} : Subgroup G).index ∣ A.N := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left hc
  have mb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have mc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  obtain ⟨V, V0, H⟩ := h.spec ha hb hc hR (((1 : G) : G ⧸ Subgroup.closure ({b, c} : Set G))) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only [ev_cons, ev_nil, mul_one, let1, let2, ac, MulAction.Quotient.smul_mk,
      smul_eq_mul, ib, ic]
    · exact QuotientGroup.eq.2 (by simpa using mb)
    · exact QuotientGroup.eq.2 (by simpa using mc))
  let φ : FreeGroup (Fin 3) →* Equiv.Perm (Fin A.N) := FreeGroup.lift (perm h)
  let ψ : FreeGroup (Fin 3) →* G := FreeGroup.lift ![a, b, c]
  have e : ∀ (g : Fin 3), (![a, b, c] g)⁻¹ = ![a, b, c] g ∧ let3 a b c g = ![a, b, c] g := by
    intro g; fin_cases g <;> simp [ia, ib, ic, let3]
  have hs : ∀ (g : Fin 3) (x : Fin A.N), V (perm h g x) = ![a, b, c] g • V x := by
    intro g x
    have := H.mul x x.2 g g.2
    rw [(e g).2, ac, (e g).1] at this
    exact this.symm
  have key : ∀ (w : FreeGroup (Fin 3)) (x : Fin A.N), V (φ w x) = ψ w • V x := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => intro x; simp
    | of g => intro x; simpa [φ, ψ] using hs g x
    | inv_of g _ =>
      intro x
      have h1 := hs g ((perm h g)⁻¹ x)
      rw [show perm h g ((perm h g)⁻¹ x) = x from Equiv.apply_symm_apply _ _] at h1
      simp only [map_inv, φ, ψ, FreeGroup.lift_apply_of]
      rw [h1, inv_smul_smul]
    | mul u v hu hv => intro x; rw [map_mul, map_mul, Equiv.Perm.mul_apply, hu, hv, mul_smul]
  letI : MulAction (FreeGroup (Fin 3)) (Fin A.N) := MulAction.compHom _ φ
  have hsmul : ∀ (w : FreeGroup (Fin 3)) (x : Fin A.N), w • x = φ w x := fun _ _ => rfl
  have horb : MulAction.orbit (FreeGroup (Fin 3)) (⟨0, h0⟩ : Fin A.N) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    have : ∀ n (hn : n < A.N), (⟨n, hn⟩ : Fin A.N) ∈ MulAction.orbit (FreeGroup (Fin 3)) (⟨0, h0⟩ : Fin A.N) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        have step : ∀ g : Fin 3, A.go n g < n → (⟨n, hn⟩ : Fin A.N) ∈ MulAction.orbit (FreeGroup (Fin 3)) (⟨0, h0⟩ : Fin A.N) := by
          intro g hg
          have h1 := ih _ hg (hg.trans hn)
          have h2 : (⟨n, hn⟩ : Fin A.N) = FreeGroup.of g • (⟨A.go n g, hg.trans hn⟩ : Fin A.N) := by
            rw [hsmul]; simp only [φ, FreeGroup.lift_apply_of]
            exact Fin.ext (h.inv' n hn g g.2).2.symm
          obtain ⟨u, hu⟩ := h1
          rw [h2, ← hu]
          exact ⟨FreeGroup.of g * u, mul_smul _ _ _⟩
        have := hd n hn
        simp only [downOk, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at this
        rcases this with rfl | h1 | h1 | h1
        · exact MulAction.mem_orbit_self _
        · exact step 0 h1
        · exact step 1 h1
        · exact step 2 h1
    exact fun x => this x x.2
  have h1 : (MulAction.stabilizer (FreeGroup (Fin 3)) (⟨0, h0⟩ : Fin A.N)).index = A.N := by
    rw [MulAction.index_stabilizer, horb, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hψ : Function.Surjective ψ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact ⟨FreeGroup.of 0, by simp [ψ]⟩
    · exact ⟨FreeGroup.of 1, by simp [ψ]⟩
    · exact ⟨FreeGroup.of 2, by simp [ψ]⟩
  rw [← Subgroup.index_comap_of_surjective _ hψ]
  conv_rhs => rw [← h1]
  refine Subgroup.index_dvd_of_le fun w hw => ?_
  have h2 : φ w ⟨0, h0⟩ = ⟨0, h0⟩ := hw
  have h3 := key w ⟨0, h0⟩
  rw [h2] at h3
  change V 0 = ψ w • V 0 at h3
  rw [V0, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at h3
  have := QuotientGroup.eq.1 h3
  rwa [inv_one, one_mul] at this

end Data
end OrderFive
