import Mathlib.Tactic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Set.Card

/-! Sets of triples that join everything: the order of a tree of triples, and common transversals. -/

namespace ReflReduce

open Classical

section
variable {V ι : Type*}

/-- The triples of `S` join everything if `U` is contracted. -/
def Jn (c₀ c₁ c₂ : ι → V) (U : Set V) (S : Finset ι) : Prop :=
  ∀ R : Setoid V, (∀ x ∈ U, ∀ y ∈ U, R x y) → (∀ e ∈ S, R (c₀ e) (c₁ e) ∧ R (c₀ e) (c₂ e)) → ∀ x y, R x y

/-- the corners -/
def cr3 (c₀ c₁ c₂ : ι → V) (e : ι) : Set V := {c₀ e, c₁ e, c₂ e}

variable {c₀ c₁ c₂ : ι → V}

lemma cr3_rel {R : Setoid V} {e : ι} : (R (c₀ e) (c₁ e) ∧ R (c₀ e) (c₂ e)) ↔
    ∀ x ∈ cr3 c₀ c₁ c₂ e, ∀ y ∈ cr3 c₀ c₁ c₂ e, R x y := by
  constructor
  · rintro ⟨h1, h2⟩
    have key : ∀ x ∈ cr3 c₀ c₁ c₂ e, R (c₀ e) x := by
      rintro x (rfl | rfl | h)
      exacts [R.refl _, h1, by rw [Set.mem_singleton_iff] at h; subst h; exact h2]
    exact fun x hx y hy => R.trans (R.symm (key x hx)) (key y hy)
  · exact fun h => ⟨h _ (Or.inl rfl) _ (Or.inr (Or.inl rfl)), h _ (Or.inl rfl) _ (Or.inr (Or.inr rfl))⟩

lemma cr3_card (e : ι) : (cr3 c₀ c₁ c₂ e).ncard ≤ 3 := by
  refine (Set.ncard_insert_le _ _).trans ?_
  have := Set.ncard_insert_le (c₁ e) {c₂ e}
  rw [Set.ncard_singleton] at this; omega

lemma cr3_sub {e : ι} {T : Set V} (h0 : c₀ e ∈ T) (h1 : c₁ e ∈ T) (h2 : c₂ e ∈ T) : cr3 c₀ c₁ c₂ e ⊆ T := by
  rintro x (rfl | rfl | h)
  exacts [h0, h1, by rw [Set.mem_singleton_iff] at h; rw [h]; exact h2]

lemma exists_step {U : Set V} {S : Finset ι} (hU : U.Nonempty) (hS : Jn c₀ c₁ c₂ U S) (hne : U ≠ Set.univ) :
    ∃ e ∈ S, (∃ x ∈ cr3 c₀ c₁ c₂ e, x ∈ U) ∧ Jn c₀ c₁ c₂ (U ∪ cr3 c₀ c₁ c₂ e) (S.erase e) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ e ∈ S, ∀ x ∈ cr3 c₀ c₁ c₂ e, x ∈ U → ∀ y ∈ cr3 c₀ c₁ c₂ e, y ∈ U := by
    intro e he x hx hxU y hy
    refine absurd (fun R hR h => ?_) (hcon e he ⟨x, hx, hxU⟩)
    refine hS R (fun p hp q hq => hR p (Or.inl hp) q (Or.inl hq)) fun f hf => ?_
    by_cases h' : f = e
    · subst h'; exact cr3_rel.2 fun p hp q hq => hR p (Or.inr hp) q (Or.inr hq)
    · exact h f (Finset.mem_erase.2 ⟨h', hf⟩)
  obtain ⟨p, hp⟩ := hU
  refine hne (Set.eq_univ_of_forall fun q => ?_)
  let R : Setoid V := ⟨fun x y => x ∈ U ↔ y ∈ U, ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩⟩
  exact (hS R (fun x hx y hy => iff_of_true hx hy) (fun e he => cr3_rel.2 fun x hx y hy =>
    ⟨fun h => key e he x hx h y hy, fun h => key e he y hy h x hx⟩) p q).1 hp

lemma card_le [Finite V] : ∀ (n : ℕ) (S : Finset ι) (U : Set V), S.card = n → U.Nonempty →
    Jn c₀ c₁ c₂ U S → Nat.card V ≤ U.ncard + 2 * n := by
  intro n
  induction n with
  | zero =>
    intro S U hn hU hS
    by_cases h : U = Set.univ
    · rw [h, Set.ncard_univ]; omega
    · obtain ⟨e, he, -⟩ := exists_step hU hS h
      rw [Finset.card_eq_zero.1 hn] at he; simp at he
  | succ n ih =>
    intro S U hn hU hS
    by_cases h : U = Set.univ
    · rw [h, Set.ncard_univ]; omega
    · obtain ⟨e, he, ⟨x, hx, hxU⟩, h3⟩ := exists_step hU hS h
      have h4 := ih _ _ (by rw [Finset.card_erase_of_mem he]; omega) (hU.mono Set.subset_union_left) h3
      have h5 : (U ∪ cr3 c₀ c₁ c₂ e).ncard ≤ U.ncard + 2 := by
        have e1 : U ∪ cr3 c₀ c₁ c₂ e = U ∪ (cr3 c₀ c₁ c₂ e \ {x}) := by
          ext y; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
          by_cases h : y = x
          · subst h; tauto
          · tauto
        rw [e1]
        refine (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        have h6 := Set.ncard_sdiff_singleton_add_one hx (Set.toFinite _)
        have h7 : (cr3 c₀ c₁ c₂ e).ncard ≤ 3 := by
          refine (Set.ncard_insert_le _ _).trans ?_
          have := Set.ncard_insert_le (c₁ e) {c₂ e}
          rw [Set.ncard_singleton] at this; omega
        omega
      omega

/-- One step in a tree: exactly one corner is old. -/
lemma tree_step [Finite V] {n : ℕ} {S : Finset ι} {U : Set V} (hn : S.card = n + 1) (hU : U.Nonempty)
    (hS : Jn c₀ c₁ c₂ U S) (hc : Nat.card V = U.ncard + 2 * (n + 1)) :
    ∃ e ∈ S, Jn c₀ c₁ c₂ (U ∪ cr3 c₀ c₁ c₂ e) (S.erase e) ∧ (S.erase e).card = n ∧
      Nat.card V = (U ∪ cr3 c₀ c₁ c₂ e).ncard + 2 * n ∧
      ((c₀ e ∈ U ∧ c₁ e ∉ U ∧ c₂ e ∉ U) ∨ (c₁ e ∈ U ∧ c₀ e ∉ U ∧ c₂ e ∉ U) ∨ (c₂ e ∈ U ∧ c₀ e ∉ U ∧ c₁ e ∉ U)) := by
  have h0 : U ≠ Set.univ := fun h => by rw [h, Set.ncard_univ] at hc; omega
  obtain ⟨e, he, ⟨x, hx, hxU⟩, h3⟩ := exists_step hU hS h0
  have c1 : (S.erase e).card = n := by rw [Finset.card_erase_of_mem he]; omega
  have h4 := card_le n _ _ c1 (hU.mono Set.subset_union_left) h3
  -- with two old corners only one point is new
  have two : ∀ y z w, cr3 c₀ c₁ c₂ e = {y, z, w} → y ∈ U → z ∈ U → False := by
    intro y z w h1 hy hz
    have e1 : U ∪ cr3 c₀ c₁ c₂ e ⊆ insert w U := by
      rw [h1]
      rintro t (h | rfl | rfl | h)
      exacts [Or.inr h, Or.inr hy, Or.inr hz, Or.inl h]
    have := (Set.ncard_le_ncard e1 (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    omega
  have up : ∀ y z w, cr3 c₀ c₁ c₂ e = {y, z, w} → y ∈ U → Nat.card V = (U ∪ cr3 c₀ c₁ c₂ e).ncard + 2 * n := by
    intro y z w h1 hy
    have e1 : U ∪ cr3 c₀ c₁ c₂ e ⊆ insert z (insert w U) := by
      rw [h1]
      rintro t (h | rfl | rfl | h)
      exacts [Or.inr (Or.inr h), Or.inr (Or.inr hy), Or.inl rfl, Or.inr (Or.inl h)]
    have := (Set.ncard_le_ncard e1 (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_insert_le _ _) 1))
    omega
  have p1 : cr3 c₀ c₁ c₂ e = {c₀ e, c₂ e, c₁ e} := by ext; simp [cr3]; tauto
  have p2 : cr3 c₀ c₁ c₂ e = {c₁ e, c₀ e, c₂ e} := by ext; simp [cr3]; tauto
  have p3 : cr3 c₀ c₁ c₂ e = {c₁ e, c₂ e, c₀ e} := by ext; simp [cr3]; tauto
  have p4 : cr3 c₀ c₁ c₂ e = {c₂ e, c₀ e, c₁ e} := by ext; simp [cr3]; tauto
  have p5 : cr3 c₀ c₁ c₂ e = {c₂ e, c₁ e, c₀ e} := by ext; simp [cr3]; tauto
  have hx' : x = c₀ e ∨ x = c₁ e ∨ x = c₂ e := by simpa [cr3] using hx
  refine ⟨e, he, h3, c1, ?_, ?_⟩
  · rcases hx' with rfl | rfl | rfl
    exacts [up _ _ _ rfl hxU, up _ _ _ p2 hxU, up _ _ _ p4 hxU]
  · rcases hx' with rfl | rfl | rfl
    · exact Or.inl ⟨hxU, fun h => two _ _ _ rfl hxU h, fun h => two _ _ _ p1 hxU h⟩
    · exact Or.inr (Or.inl ⟨hxU, fun h => two _ _ _ p2 hxU h, fun h => two _ _ _ p3 hxU h⟩)
    · exact Or.inr (Or.inr ⟨hxU, fun h => two _ _ _ p4 hxU h, fun h => two _ _ _ p5 hxU h⟩)

end

section
variable {M : Type*} [CommGroup M] [Finite M]

lemma fib_card (S J : Subgroup M) (h : S ≤ J) (c : M ⧸ J) :
    Nat.card {q : M ⧸ S // QuotientGroup.map S J (MonoidHom.id M) h q = c} * Nat.card S = Nat.card J := by
  set f := QuotientGroup.map S J (MonoidHom.id M) h
  have hf : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y; exact ⟨(x : M ⧸ S), rfl⟩
  have h1 : Nat.card {q : M ⧸ S // f q = c} = Nat.card f.ker := by
    obtain ⟨q₀, rfl⟩ := hf c
    refine Nat.card_congr ⟨fun q => ⟨q.1 * q₀⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, q.2, mul_inv_cancel]⟩,
      fun k => ⟨k.1 * q₀, by rw [map_mul, MonoidHom.mem_ker.1 k.2, one_mul]⟩, fun q => by simp, fun k => by simp⟩
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have h3 : Nat.card ((M ⧸ S) ⧸ f.ker) = Nat.card (M ⧸ J) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv
  have h4 := Subgroup.card_eq_card_quotient_mul_card_subgroup S
  have h5 := Subgroup.card_eq_card_quotient_mul_card_subgroup J
  rw [h1]
  refine Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := M ⧸ J)) ?_
  rw [← h5, h4, h2, h3, mul_assoc]

/-- **A common transversal** of two subgroups with the same order in an abelian group. -/
theorem transversal (S₁ S₂ : Subgroup M) (h : Nat.card S₁ = Nat.card S₂) :
    ∃ A : Finset M, A.card * Nat.card S₁ ≤ Nat.card M ∧ (∀ m, ∃ x ∈ A, x⁻¹ * m ∈ S₁) ∧ ∀ m, ∃ x ∈ A, x⁻¹ * m ∈ S₂ := by
  set J := S₁ ⊔ S₂
  have e : ∀ c : M ⧸ J, Nonempty ({q : M ⧸ S₁ // QuotientGroup.map S₁ J (MonoidHom.id M) le_sup_left q = c} ≃
      {q : M ⧸ S₂ // QuotientGroup.map S₂ J (MonoidHom.id M) le_sup_right q = c}) := fun c => by
    refine Finite.card_eq.1 (Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := S₁)) ?_)
    rw [fib_card S₁ J le_sup_left c, h, fib_card S₂ J le_sup_right c]
  let E : M ⧸ S₁ ≃ M ⧸ S₂ := Equiv.ofFiberEquiv fun c => (e c).some
  have hE : ∀ q, QuotientGroup.map S₂ J (MonoidHom.id M) le_sup_right (E q) =
      QuotientGroup.map S₁ J (MonoidHom.id M) le_sup_left q := fun q => Equiv.ofFiberEquiv_map _ q
  have hx : ∀ q : M ⧸ S₁, ∃ m : M, (m : M ⧸ S₁) = q ∧ (m : M ⧸ S₂) = E q := by
    intro q
    obtain ⟨m₁, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨m₂, h2⟩ := QuotientGroup.mk_surjective (E (m₁ : M ⧸ S₁))
    have h3 := hE (m₁ : M ⧸ S₁)
    change _ = E (m₁ : M ⧸ S₁) at h2
    rw [← h2] at h3
    have h4 : ((m₂ : M) : M ⧸ J) = (m₁ : M) := h3
    obtain ⟨s, hs, s', hs', h5⟩ := Subgroup.mem_sup.1 (QuotientGroup.eq.1 h4.symm)
    refine ⟨m₁ * s, QuotientGroup.mk_mul_of_mem _ hs, ?_⟩
    change _ = E (m₁ : M ⧸ S₁)
    rw [← h2, QuotientGroup.eq]
    have : (m₁ * s)⁻¹ * m₂ = s' := by
      rw [inv_mul_eq_iff_eq_mul, mul_assoc, h5, mul_inv_cancel_left]
    rw [this]; exact hs'
  choose f f1 f2 using hx
  have : Fintype (M ⧸ S₁) := Fintype.ofFinite _
  refine ⟨Finset.univ.image f, ?_, fun m => ⟨f m, by simp, QuotientGroup.eq.1 (f1 _)⟩, fun m =>
    ⟨f (E.symm m), by simp, QuotientGroup.eq.1 ?_⟩⟩
  · rw [Subgroup.card_eq_card_quotient_mul_card_subgroup S₁]
    refine Nat.mul_le_mul_right _ (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  · rw [f2, Equiv.apply_symm_apply]
end

end ReflReduce
