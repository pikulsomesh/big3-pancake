import Shifts.AbelianLift
import Shifts.SymplecticType
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Lifting a tour through pairs of twins, with a prescribed step

`π` pairs the elements of `D` (twins). `N` is a commutative normal subgroup, and every `s ∈ D` is
conjugate under `N` only to `s` and `π s`. A tour of the set of `N`-orbits lifts to a tour of all
points, and here we may prescribe one step. The reason is a count: in the largest cycle, every point
other than the prescribed `x` comes with its twin, and all layers contain the same number of points.
-/

open Equiv

namespace Shifts

variable {G V Q : Type*} [Group G] [MulAction G V]

/-- A finite set with a fixed-point free involution is even. -/
lemma even_of_invol {α : Type*} (s : Finset α) (g : α → α) (h1 : ∀ a ∈ s, g a ∈ s)
    (h2 : ∀ a ∈ s, g a ≠ a) (h3 : ∀ a ∈ s, g (g a) = a) : Even s.card := by
  classical
  have : ∑ _a ∈ s, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ => g a) (fun _ _ => by decide) (fun a ha _ => h2 a ha)
      (fun a ha => h1 a ha) fun a ha => h3 a ha
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact (ZMod.natCast_eq_zero_iff_even).1 this

theorem twin_lift [Finite V] [Finite Q] [Finite G] {D : Set G} (hsq : ∀ d ∈ D, d * d = 1)
    (π : G → G) (hπD : ∀ u ∈ D, π u ∈ D) (hππ : ∀ u ∈ D, π (π u) = u)
    (hcom : ∀ u ∈ D, u * π u = π u * u)
    (N : Subgroup G) (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    (hN1 : ∀ a ∈ N, ∀ s ∈ D, a * s * a⁻¹ = s ∨ a * s * a⁻¹ = π s) (hN2 : ∀ s ∈ D, s * π s ∈ N)
    (hgen : N = Subgroup.closure {a | ∃ u ∈ D, a = u * π u})
    (hfree : ∀ s ∈ D, ∀ v : V, s • v ≠ v → (s * π s) • v ≠ v)
    (hfix : ∀ u ∈ D, ∃ v : V, (u * π u) • v = v)
    (q : V → Q) (hq : ∀ x y, q x = q y ↔ ∃ a ∈ N, a • x = y) (τ : Perm Q)
    (hτ : ∀ β, τ β ≠ β ∧ ∃ s ∈ D, ∀ x, q x = β → q (s • x) = τ β) (hone : ∀ β γ, τ.SameCycle β γ)
    {x : V} {r : G} (hr : r ∈ D) (hrx : ∀ y, q y = q x → q (r • y) = τ (q x)) :
    ∃ σ : Perm V, Tour D ⊤ (Set.univ : Set V) σ ∧ σ x = r • x := by
  classical
  have : ∀ β, ∃ s ∈ D, (∀ x, q x = β → q (s • x) = τ β) ∧ (β = q x → s = r) := by
    intro β
    by_cases h : β = q x
    · subst h; exact ⟨r, hr, hrx, fun _ => rfl⟩
    · obtain ⟨-, s, hs, h1⟩ := hτ β; exact ⟨s, hs, h1, fun h' => absurd h' h⟩
  choose s hsD hsq' hsr using this
  have hqM : ∀ a ∈ N, ∀ x, q (a • x) = q x := fun a ha x => ((hq x _).2 ⟨a, ha, rfl⟩).symm
  -- the twin of a point
  let st : V → V := fun y => (s (q y) * π (s (q y))) • y
  have hqst : ∀ y, q (st y) = q y := fun y => hqM _ (hN2 _ (hsD _)) y
  have hst1 : ∀ y, s (q y) • st y = π (s (q y)) • y := fun y => by
    show s (q y) • (s (q y) * π (s (q y))) • y = _
    rw [smul_smul, ← mul_assoc, hsq _ (hsD _), one_mul]
  have hst2 : ∀ y, π (s (q y)) • st y = s (q y) • y := fun y => by
    show π (s (q y)) • (s (q y) * π (s (q y))) • y = _
    rw [smul_smul, hcom _ (hsD _), ← mul_assoc, hsq _ (hπD _ (hsD _)), one_mul]
  have hstst : ∀ y, st (st y) = y := fun y => by
    show (s (q (st y)) * π (s (q (st y)))) • st y = y
    rw [hqst, hcom _ (hsD _), mul_smul, hst1, smul_smul, hsq _ (hπD _ (hsD _)), one_smul]
  have hsmove : ∀ y, s (q y) • y ≠ y := fun y h => (hτ (q y)).1 (by rw [← hsq' _ y rfl, h])
  have hstne : ∀ y, st y ≠ y := fun y => hfree _ (hsD _) y (hsmove y)
  have hqπ : ∀ y, q (π (s (q y)) • y) = τ (q y) := fun y => by
    rw [← hst1, hsq' _ _ (hqst y)]
  let St : V → V → Prop := fun y z => z = s (q y) • y ∨ z = π (s (q y)) • y
  have hstepq : ∀ {y z : V}, St y z → q z = τ (q y) := by
    rintro y _ (rfl | rfl)
    · exact hsq' _ y rfl
    · exact hqπ y
  have hStst : ∀ {y z : V}, St (st y) z ↔ St y z := by
    intro y z
    show (z = s (q (st y)) • st y ∨ z = π (s (q (st y))) • st y) ↔ _
    rw [hqst, hst1, hst2]; exact Or.comm
  let A : Set (Perm V) := {ρ | (∀ y, St y (ρ y)) ∧ ρ x = r • x}
  have hA : A.Nonempty := by
    have hinj : Function.Injective fun y : V => s (q y) • y := by
      intro y z h
      have h1 : τ (q y) = τ (q z) := by rw [← hsq' _ y rfl, ← hsq' _ z rfl]; exact congrArg q h
      have h2 := τ.injective h1
      simp only [h2] at h
      exact MulAction.injective _ h
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), fun y => Or.inl rfl, ?_⟩
    show s (q x) • x = r • x
    rw [hsr _ rfl]
  obtain ⟨ρ, ⟨hρ, hρx⟩, hmax⟩ := Set.exists_max_image A
    (fun ρ => {z | ρ.SameCycle x z}.ncard) (Set.toFinite _) hA
  let C : Set V := {z | ρ.SameCycle x z}
  have hxC : x ∈ C := Perm.SameCycle.refl _ _
  have hρq : ∀ y, q (ρ y) = τ (q y) := fun y => hstepq (hρ y)
  have hCρ : ∀ {y}, y ∈ C → ρ y ∈ C := fun h => Perm.sameCycle_apply_right.2 h
  have hCi : ∀ {y}, ρ y ∈ C → y ∈ C := fun h => Perm.sameCycle_apply_right.1 h
  have hW0 : ∀ y ∈ C, y ≠ x → st y ∈ C := by
    intro y hy hyx
    by_contra hy'
    have hx' : st y ≠ x := fun h => hy' (h ▸ hxC)
    have hmem : ρ * swap y (st y) ∈ A := by
      refine ⟨fun z => ?_, ?_⟩
      · by_cases h1 : z = y
        · subst h1
          rw [Perm.mul_apply, swap_apply_left]
          exact hStst.1 (hρ (st z))
        · by_cases h2 : z = st y
          · rw [h2, Perm.mul_apply, swap_apply_right]; exact hStst.2 (hρ y)
          · rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]; exact hρ z
      · rw [Perm.mul_apply, swap_apply_of_ne_of_ne hyx.symm hx'.symm]; exact hρx
    have hne : ¬ ρ.SameCycle y (st y) := fun h => hy' (Perm.SameCycle.trans hy h)
    have hj := NormalCayley.sameCycle_mul_swap ρ y (st y) hne
    have hlt : C ⊂ {z | (ρ * swap y (st y)).SameCycle x z} := by
      have h0 := hj x (Or.inl hy.symm)
      refine ⟨fun z hz => h0.symm.trans (hj z (Or.inl (hy.symm.trans hz))), fun h => hy' (h ?_)⟩
      exact h0.symm.trans (hj (st y) (Or.inr (.refl _ _)))
    exact absurd (hmax _ hmem) (not_le_of_gt (Set.ncard_lt_ncard hlt (Set.toFinite _)))
  -- the twin of `x` is in `C` too, by counting
  have hWx : st x ∈ C := by
    by_contra hc
    have : Fintype V := Fintype.ofFinite V
    let L : Q → Finset V := fun β => Finset.univ.filter fun z => z ∈ C ∧ q z = β
    have hL : ∀ β z, z ∈ L β ↔ z ∈ C ∧ q z = β := fun β z => by simp [L]
    have c1 : (L (q x)).card = (L (τ (q x))).card := by
      refine Finset.card_bij (fun z _ => ρ z) ?_ (fun a _ b _ h => ρ.injective h) ?_
      · intro z hz
        rw [hL] at hz ⊢
        exact ⟨hCρ hz.1, by rw [hρq, hz.2]⟩
      · intro z hz
        rw [hL] at hz
        have hzu : ρ (ρ⁻¹ z) = z := ρ.apply_symm_apply z
        refine ⟨ρ⁻¹ z, ?_, hzu⟩
        rw [hL]
        exact ⟨hCi (by rw [hzu]; exact hz.1), τ.injective (by rw [← hρq, hzu, hz.2])⟩
    have c2 : Even (L (τ (q x))).card := by
      refine even_of_invol _ st (fun a ha => ?_) (fun a _ => hstne a) fun a _ => hstst a
      rw [hL] at ha ⊢
      refine ⟨hW0 a ha.1 ?_, by rw [hqst, ha.2]⟩
      rintro rfl; exact (hτ (q a)).1 ha.2.symm
    have c3 : Even ((L (q x)).erase x).card := by
      refine even_of_invol _ st (fun a ha => ?_) (fun a _ => hstne a) fun a _ => hstst a
      rw [Finset.mem_erase, hL] at ha ⊢
      refine ⟨fun h => hc ?_, hW0 a ha.2.1 ha.1, by rw [hqst, ha.2.2]⟩
      rw [← h, hstst]; exact ha.2.1
    have c4 : x ∈ L (q x) := (hL _ _).2 ⟨hxC, rfl⟩
    have c5 := Finset.card_erase_add_one c4
    rw [← c1, ← c5] at c2
    exact (Nat.not_even_iff_odd.2 (c3.add_one)) c2
  have hW : ∀ y ∈ C, st y ∈ C := fun y hy => by
    by_cases h : y = x
    · rw [h]; exact hWx
    · exact hW0 y hy h
  -- everything that can follow a point of `C` is in `C`
  have hE : ∀ v ∈ C, ∀ z, St v z → z ∈ C := by
    intro v hv z hz
    have h1 := hCρ hv
    have h2 := hCρ (hW v hv)
    have h3 := hρ v
    have h4 := hStst.1 (hρ (st v))
    have h5 : ρ v ≠ ρ (st v) := fun h => hstne v (ρ.injective h).symm
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rcases hz with rfl | rfl
    · rwa [← h3]
    · exact absurd (h3.trans h4.symm) h5
    · rwa [← h3]
    · rwa [← h4]
    · rwa [← h4]
    · rwa [← h3]
    · exact absurd (h3.trans h4.symm) h5
    · rwa [← h3]
  let P : V → G → Prop := fun y a => ∀ z ∈ C, q z = q y → a • z ∈ C
  have hP1 : ∀ y, ∀ a ∈ N, P y a → P (ρ y) a := by
    intro y a ha hya z hz hzq
    have hzu : ρ (ρ⁻¹ z) = z := ρ.apply_symm_apply z
    have huC : ρ⁻¹ z ∈ C := hCi (by rw [hzu]; exact hz)
    have huq : q (ρ⁻¹ z) = q y := τ.injective (by rw [← hρq, ← hρq, hzu, hzq])
    have hv := hya _ huC huq
    have h1 := hρ (ρ⁻¹ z)
    rw [hzu] at h1
    set u := ρ⁻¹ z
    refine hE _ hv _ ?_
    show a • z = s (q (a • u)) • a • u ∨ a • z = π (s (q (a • u))) • a • u
    rw [hqM a ha]
    have key : ∀ t ∈ D, a • t • u = t • a • u ∨ a • t • u = π t • a • u := by
      intro t ht
      have h2 : a • t • u = (a * t * a⁻¹) • a • u := by
        rw [smul_smul, smul_smul]; congr 1; group
      rw [h2]
      rcases hN1 a ha t ht with h3 | h3 <;> rw [h3]
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h1 with h1 | h1
    · rw [h1]; exact key _ (hsD _)
    · rw [h1]
      have := key _ (hπD _ (hsD (q u)))
      rw [hππ _ (hsD _)] at this
      exact this.symm
  have hPi : ∀ y, ∀ a ∈ N, P y a → ∀ i : ℕ, P ((ρ ^ i) y) a := by
    intro y a ha h i
    induction i with
    | zero => exact h
    | succ i ih => rw [pow_succ', Perm.mul_apply]; exact hP1 _ a ha ih
  have hPC : ∀ y ∈ C, ∀ z ∈ C, ∀ a ∈ N, P y a → P z a := by
    intro y hy z hz a ha h
    obtain ⟨i, hi⟩ := (Perm.SameCycle.trans (Perm.SameCycle.symm hy) hz).exists_nat_pow_eq
    rw [← hi]; exact hPi y a ha h i
  have hmeet : ∀ v, ∃ z ∈ C, q z = q v := by
    intro v
    obtain ⟨i, hi⟩ := (hone (q x) (q v)).exists_nat_pow_eq
    refine ⟨(ρ ^ i) x, ⟨i, by simp⟩, ?_⟩
    rw [← hi]
    clear hi
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Perm.mul_apply, hρq, ih, pow_succ', Perm.mul_apply]
  let R : Subgroup G :=
    { carrier := {a | a ∈ N ∧ P x a}
      one_mem' := ⟨N.one_mem, fun z hz _ => by rwa [one_smul]⟩
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨N.mul_mem ha hb, fun z hz hzq => by
          rw [mul_smul]; exact ha' _ (hb' z hz hzq) (by rw [hqM b hb, hzq])⟩
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨N.inv_mem ha, ?_⟩
        have hpow : ∀ i : ℕ, P x (a ^ i) := by
          intro i
          induction i with
          | zero => intro z hz _; rwa [pow_zero, one_smul]
          | succ i ih =>
            intro z hz hzq
            rw [pow_succ', mul_smul]
            exact ha' _ (ih z hz hzq) (by rw [hqM _ (N.pow_mem ha i), hzq])
        have : a⁻¹ = a ^ (orderOf a - 1) := by
          rw [inv_eq_iff_mul_eq_one, ← pow_succ',
            Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
        rw [this]; exact hpow _ }
  have hMR : N ≤ R := by
    conv_lhs => rw [hgen]
    rw [Subgroup.closure_le]
    rintro a ⟨u, hu, rfl⟩
    have ha := hN2 u hu
    obtain ⟨v, hav⟩ := hfix u hu
    refine ⟨ha, ?_⟩
    obtain ⟨z, hz, hzq⟩ := hmeet v
    refine hPC z hz x hxC _ ha fun z' hz' hzq' => ?_
    obtain ⟨b, hb, rfl⟩ := (hq v z').1 (hzq'.trans hzq).symm
    rw [smul_smul, hcomm _ ha b hb, mul_smul, hav]; exact hz'
  have hall : ∀ v, v ∈ C := by
    intro v
    obtain ⟨z, hz, hzq⟩ := hmeet v
    obtain ⟨b, hb, rfl⟩ := (hq z v).1 hzq
    exact hPC x hxC z hz b hb (hMR hb).2 z hz rfl
  refine ⟨ρ, ⟨fun x hx => absurd trivial hx, fun y _ => ?_, fun x _ y =>
    ⟨fun _ => Perm.SameCycle.trans (Perm.SameCycle.symm (hall x)) (hall y), fun _ => trivial⟩⟩, hρx⟩
  rcases hρ y with h | h
  · exact ⟨_, hsD _, trivial, h⟩
  · exact ⟨_, hπD _ (hsD _), trivial, h⟩

end Shifts

#print axioms Shifts.twin_lift
