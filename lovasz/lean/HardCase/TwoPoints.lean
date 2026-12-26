import HardCase.LastSwitch

/-! A loop of either parity. The points of a toggled closed walk `a x₁ a x₂ ⋯` are contracted to
two points, one for the points with letter `b` and one for those with letter `c`. A forest of
triples that then joins everything gives a Hamilton cycle, if the graph is bipartite. The number of
points after the contraction is odd exactly when the loop has the parity that the contraction to
one point does not allow. -/

namespace HardCase

open TheoremD hiding Good Good.const Good.connected
open Module PathTheorem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- `Z₁`, `Z₂` and the triples of `S` join all points: like `JoinsAll`, but `Z₁` and `Z₂` are not
joined to each other. -/
def JoinsTwo (a b : G) (Z₁ Z₂ : Set (G ⧸ D)) (S : Finset G) : Prop :=
  ∀ R : Setoid (G ⧸ D), (∀ x ∈ Z₁, ∀ y ∈ Z₁, R x y) → (∀ x ∈ Z₂, ∀ y ∈ Z₂, R x y) →
    (∀ g ∈ S, R (g : G) (g * a : G) ∧ R (g : G) (g * b * a : G)) → ∀ x y, R x y

section Hexagon
variable (H : Hex a b D)
include H

lemma hexagon_a {e x : G} (hx : x ∈ hexagon a b e) : x * a ∈ hexagon a b e := by
  rw [mem_hexagon] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [H.aa, H.aba, H.bb, true_or, or_true]

lemma hexagon_eq {e x y : G} (hx : x ∈ hexagon a b e) (hy : y ∈ hexagon a b x) :
    y ∈ hexagon a b e := by
  rw [mem_hexagon] at hx hy ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [H.aa, H.bb, H.aba] at hy ⊢) <;> tauto

lemma hexagon_const {L : Type*} {f : G ⧸ D → L} {e x : G} (hx : x ∈ hexagon a b e)
    (h1 : f (e : G) = f (e * a : G)) (h2 : f (e : G) = f (e * b * a : G)) :
    f (x : G) = f (e : G) := by
  rw [mem_hexagon] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.pb, h1.symm, h2.symm]

omit H in
lemma mem_hexagon_self (e : G) : e ∈ hexagon a b e := mem_hexagon.2 (Or.inl rfl)

lemma hexagon_symm' {e x : G} (hx : x ∈ hexagon a b e) : e ∈ hexagon a b x := by
  rw [mem_hexagon] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [H.aa, H.bb]

end Hexagon

open Classical in
/-- A direction of the cycles, from a rule `up` that alternates along the `b`- and `c`-edges. -/
lemma directed_of_up (I : Invs a b c) {col : G → G} (hv : Valid a b c col) (up : G → Prop)
    (hb : ∀ x, up (x * b) ↔ ¬ up x) (hc : ∀ x, up (x * c) ↔ ¬ up x)
    (ha : ∀ x, col x ≠ a → ((up x ↔ col x = b) ↔ ¬ (up (x * a) ↔ col (x * a) = b))) :
    Directed a b c col fun x =>
      if (if up x then b else c) = col x then a else if up x then b else c := by
  have hcol : ∀ x, col x ≠ a → col (x * a) ≠ a := by
    intro x hx h
    have h1 := (hv (x * a)).2
    rw [h, mul_assoc, I.a2, mul_one] at h1
    exact hx h1
  have h0 : ∀ x, col x ≠ a → ((if up x then b else c) = col x ↔ (up x ↔ col x = b)) := by
    intro x hx
    have h1 := (hv x).1
    have h2 := I.bc
    by_cases h : up x <;> rcases h1 with h1 | h1 | h1 <;> simp_all [eq_comm]
  refine ⟨hv, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · beta_reduce; split_ifs <;> simp
  · have h2 : a ≠ (if up x then b else c) := by split_ifs; exacts [I.ab, I.ac]
    beta_reduce
    generalize (if up x then b else c) = t at h2 ⊢
    by_cases h1 : t = col x
    · rw [ite_eq_left h1, ← h1]; exact h2
    · rw [ite_eq_right h1]; exact h1
  · beta_reduce
    by_cases h1 : (if up x then b else c) = col x
    · rw [ite_eq_left h1]
      have hx : col x ≠ a := by
        rw [← h1]; split_ifs; exacts [I.ab.symm, I.ac.symm]
      have h2 : ¬ (if up (x * a) then b else c) = col (x * a) := by
        rw [h0 _ (hcol x hx)]
        exact (ha x hx).1 ((h0 x hx).1 h1)
      rw [ite_eq_right h2]
      split_ifs; exacts [I.ab.symm, I.ac.symm]
    · rw [ite_eq_right h1]
      by_cases h : up x
      · rw [ite_eq_left h]
        have h2 : ¬ up (x * b) := by rw [hb]; exact not_not.2 h
        rw [ite_eq_right h2]
        split_ifs; exacts [I.ab, I.bc.symm]
      · rw [ite_eq_right h]
        have h2 : up (x * c) := by rw [hc]; exact h
        rw [ite_eq_left h2]
        split_ifs; exacts [I.ac, I.bc]

/-- What a function has to satisfy to be constant on the two contracted sets and on `S`. -/
structure TwoFlat (a b : G) (Z₁ Z₂ : Finset (G ⧸ D)) (S : Finset G) (f : G ⧸ D → ℚ) : Prop where
  z₁ : ∀ x ∈ Z₁, ∀ y ∈ Z₁, f x = f y
  z₂ : ∀ x ∈ Z₂, ∀ y ∈ Z₂, f x = f y
  tri : ∀ e ∈ S, f (e : G) = f (e * a : G) ∧ f (e : G) = f (e * b * a : G)

lemma JoinsTwo.const {Z₁ Z₂ : Finset (G ⧸ D)} {S : Finset G}
    (h : JoinsTwo a b (Z₁ : Set (G ⧸ D)) Z₂ S) {f : G ⧸ D → ℚ} (hf : TwoFlat a b Z₁ Z₂ S f) (x y) :
    f x = f y := h (Setoid.ker f) hf.z₁ hf.z₂ hf.tri x y

open Classical in
/-- The values on the triples of a forest can be prescribed. -/
lemma JoinsTwo.free [Fintype G] {Z₁ Z₂ : Finset (G ⧸ D)} {S : Finset G} (hZ₁ : Z₁.Nonempty)
    (hZ₂ : Z₂.Nonempty) (h : JoinsTwo a b (Z₁ : Set (G ⧸ D)) Z₂ S)
    (hS : 2 * S.card + Z₁.card + Z₂.card = Nat.card (G ⧸ D) + 1) (x y : G → ℚ) :
    ∃ f : G ⧸ D → ℚ, (∀ p ∈ Z₁, ∀ q ∈ Z₁, f p = f q) ∧ (∀ p ∈ Z₂, ∀ q ∈ Z₂, f p = f q) ∧
      ∀ e ∈ S, f (e * a : G) - f (e : G) = x e ∧ f (e * b * a : G) - f (e : G) = y e := by
  let W : Submodule ℚ (G ⧸ D → ℚ) := constOn Z₁ ⊓ constOn Z₂
  let L : W →ₗ[ℚ] (S → ℚ) × (S → ℚ) :=
    { toFun := fun f => (fun e => f.1 (e.1 * a : G) - f.1 (e.1 : G),
        fun e => f.1 (e.1 * b * a : G) - f.1 (e.1 : G))
      map_add' := fun f g => by
        ext e <;> simp <;> ring
      map_smul' := fun q f => by
        ext e <;> simp <;> ring }
  have hker : finrank ℚ (LinearMap.ker L) ≤ 1 := by
    let one : W := ⟨fun _ => 1, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    have : LinearMap.ker L ≤ Submodule.span ℚ {one} := by
      intro f hf
      rw [LinearMap.mem_ker] at hf
      have h1 := congrArg Prod.fst hf
      have h2 := congrArg Prod.snd hf
      have hc := h.const (f := f.1) ⟨fun x hx y hy => f.2.1 x hx y hy,
        fun x hx y hy => f.2.2 x hx y hy, fun g hg =>
        ⟨(sub_eq_zero.1 (congrFun h1 ⟨g, hg⟩)).symm, (sub_eq_zero.1 (congrFun h2 ⟨g, hg⟩)).symm⟩⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨f.1 ((1 : G) : G ⧸ D), Subtype.ext (funext fun x => ?_)⟩
      have : f.1 ((1 : G) : G ⧸ D) = f.1 x := hc _ _
      simp [one, this]
    exact (Submodule.finrank_mono this).trans
      ((finrank_span_le_card ({one} : Set W)).trans (by simp))
  have hW₁ := finrank_constOn Z₁ hZ₁
  have hW₂ := finrank_constOn Z₂ hZ₂
  have hW := Submodule.finrank_sup_add_finrank_inf_eq (constOn Z₁) (constOn Z₂)
  have hV := Submodule.finrank_le (constOn Z₁ ⊔ constOn Z₂)
  rw [finrank_fintype_fun_eq_card] at hV
  have hW' : finrank ℚ W = finrank ℚ ↥(constOn Z₁ ⊓ constOn Z₂) := rfl
  have hrn := L.finrank_range_add_finrank_ker
  have hcod : finrank ℚ ((S → ℚ) × (S → ℚ)) = 2 * S.card := by
    rw [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_coe]; ring
  rw [Nat.card_eq_fintype_card] at hS
  have htop : LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le (LinearMap.range L)
    omega
  obtain ⟨f, hf⟩ := LinearMap.range_eq_top.1 htop (fun e => x e.1, fun e => y e.1)
  exact ⟨f.1, f.2.1, f.2.2, fun e he => ⟨congrFun (congrArg Prod.fst hf) ⟨e, he⟩,
    congrFun (congrArg Prod.snd hf) ⟨e, he⟩⟩⟩

open Classical in
/-- Some triple of the forest separates `Z₁` from `Z₂`. -/
lemma JoinsTwo.exists_separating [Fintype G] {Z₁ Z₂ : Finset (G ⧸ D)} {S : Finset G}
    (hZ₁ : Z₁.Nonempty) (hZ₂ : Z₂.Nonempty) (hZ : Disjoint Z₁ Z₂)
    (h : JoinsTwo a b (Z₁ : Set (G ⧸ D)) Z₂ S)
    (hS : 2 * S.card + Z₁.card + Z₂.card = Nat.card (G ⧸ D) + 1) :
    ∃ e ∈ S, ∃ θ : G ⧸ D → ℚ, TwoFlat a b Z₁ Z₂ (S.erase e) θ ∧ (∀ p, θ p = 0 ∨ θ p = 1) ∧
      (∀ p ∈ Z₁, θ p = 1) ∧ ∀ p ∈ Z₂, θ p = 0 := by
  obtain ⟨z₁, h1⟩ := hZ₁
  obtain ⟨z₂, h2⟩ := hZ₂
  obtain ⟨e, he, f, hf, hne⟩ : ∃ e ∈ S, ∃ f : G ⧸ D → ℚ, TwoFlat a b Z₁ Z₂ (S.erase e) f ∧
      f z₁ ≠ f z₂ := by
    by_contra hcon
    push Not at hcon
    let g : G ⧸ D → ℚ := fun p => if p ∈ Z₁ then 1 else 0
    choose F hF1 hF2 hF3 using fun e : G => h.free ⟨z₁, h1⟩ ⟨z₂, h2⟩ hS
      (fun e' => if e' = e then g (e * a : G) - g (e : G) else 0)
      (fun e' => if e' = e then g (e * b * a : G) - g (e : G) else 0)
    have hF : ∀ e ∈ S, F e z₁ = F e z₂ := fun e he => hcon e he (F e) ⟨hF1 e, hF2 e, by
      intro e' he'
      have h3 := hF3 e e' (Finset.mem_of_mem_erase he')
      simp only [Finset.ne_of_mem_erase he', ite_false] at h3
      exact ⟨(sub_eq_zero.1 h3.1).symm, (sub_eq_zero.1 h3.2).symm⟩⟩
    have hz₂ : z₂ ∉ Z₁ := fun h3 => Finset.disjoint_left.1 hZ h3 h2
    have key := h.const (f := fun p => g p - ∑ e ∈ S, F e p) ⟨?_, ?_, ?_⟩ z₁ z₂
    · simp only [Finset.sum_congr rfl hF, g, h1, hz₂, ite_true, ite_false] at key
      linarith
    · intro x hx y hy
      simp only [g, hx, hy, ite_true, Finset.sum_congr rfl fun e _ => hF1 e x hx y hy]
    · intro x hx y hy
      have hx' : x ∉ Z₁ := fun h3 => Finset.disjoint_left.1 hZ h3 hx
      have hy' : y ∉ Z₁ := fun h3 => Finset.disjoint_left.1 hZ h3 hy
      simp only [g, hx', hy', ite_false, Finset.sum_congr rfl fun e _ => hF2 e x hx y hy]
    · intro e' he'
      have h3 : ∑ e ∈ S, (F e (e' * a : G) - F e (e' : G)) = g (e' * a : G) - g (e' : G) := by
        rw [Finset.sum_congr rfl fun e _ => (hF3 e e' he').1]; simp [he']
      have h4 : ∑ e ∈ S, (F e (e' * b * a : G) - F e (e' : G)) =
          g (e' * b * a : G) - g (e' : G) := by
        rw [Finset.sum_congr rfl fun e _ => (hF3 e e' he').2]; simp [he']
      rw [Finset.sum_sub_distrib] at h3 h4
      constructor <;> linarith
  refine ⟨e, he, fun p => if f p = f z₁ then 1 else 0, ⟨?_, ?_, ?_⟩, fun p => ?_, ?_, ?_⟩
  · intro x hx y hy; simp only [hf.z₁ x hx y hy]
  · intro x hx y hy; simp only [hf.z₂ x hx y hy]
  · intro e' he'; have h3 := hf.tri e' he'; simp only [← h3.1, ← h3.2, and_self]
  · beta_reduce; split_ifs <;> simp
  · intro p hp; simp only [hf.z₁ p hp z₁ h1, ite_true]
  · intro p hp; simp only [hf.z₂ p hp z₂ h2, hne.symm, ite_false]

/-- "On one cycle" as a relation between points. -/
lemma Good.exists_rel {Z : Set (G ⧸ D)} {T : Finset G} {col : G → G}
    (hG : Good a b c Z T col) (hD : D = Subgroup.closure {b, c}) (I : Invs a b c) :
    ∃ Q : Setoid (G ⧸ D), ∀ g g' : G, Q (g : G) (g' : G) ↔ (fac a b c col).Reachable g g' := by
  have hcoset : ∀ d ∈ D, ∀ g, (fac a b c col).Reachable g (g * d) := by
    intro d hd
    rw [hD] at hd
    have hs : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y ∧ ∀ g, (fac a b c col).Reachable g (g * y) := by
      rintro y (rfl | rfl)
      exacts [⟨inv_eq_of_mul_eq_one_left I.b2, hG.rb⟩, ⟨inv_eq_of_mul_eq_one_left I.c2, hG.rc⟩]
    induction hd using Subgroup.closure_induction_right with
    | one => intro g; rw [mul_one]
    | mul_right x _ y hy h => intro g; rw [← mul_assoc]; exact (h g).trans ((hs y hy).2 _)
    | mul_inv_cancel x _ y hy h =>
      intro g; rw [(hs y hy).1, ← mul_assoc]; exact (h g).trans ((hs y hy).2 _)
  have hmk : ∀ g g' : G, (g : G ⧸ D) = g' → (fac a b c col).Reachable g g' := by
    intro g g' h
    have := hcoset _ (QuotientGroup.eq.1 h) g
    simpa using this
  refine ⟨Setoid.comap (Quotient.out : G ⧸ D → G) (fac a b c col).reachableSetoid, fun g g' => ?_⟩
  have h1 := hmk _ _ (QuotientGroup.out_eq' (g : G ⧸ D))
  have h2 := hmk _ _ (QuotientGroup.out_eq' (g' : G ⧸ D))
  exact ⟨fun h => (h1.symm.trans h).trans h2, fun h => (h1.trans h).trans h2.symm⟩

open Classical in
/-- Switching the triples of `S` other than `e`. -/
lemma JoinsTwo.switch [Fintype G] (H : Hex a b D) (I : Invs a b c) (hcD : c ∈ D)
    {Z₁ Z₂ : Finset (G ⧸ D)} {S : Finset G} (hZ₁ : Z₁.Nonempty) (hZ₂ : Z₂.Nonempty)
    (h : JoinsTwo a b (Z₁ : Set (G ⧸ D)) Z₂ S)
    (hS : 2 * S.card + Z₁.card + Z₂.card = Nat.card (G ⧸ D) + 1) {e : G}
    {θ : G ⧸ D → ℚ} (hθ : TwoFlat a b Z₁ Z₂ (S.erase e) θ) (h1 : ∀ p ∈ Z₁, θ p = 1)
    (h2 : ∀ p ∈ Z₂, θ p = 0) {col : G → G}
    (hG : Good a b c ((Z₁ ∪ Z₂ : Finset (G ⧸ D)) : Set (G ⧸ D)) ∅ col) :
    ∃ col', Good a b c ((Z₁ ∪ Z₂ : Finset (G ⧸ D)) : Set (G ⧸ D)) (S.erase e) col' ∧
      (∀ e' ∈ S.erase e, ∀ x ∈ hexagon a b e', col' x = b) ∧
      ∀ x, (∀ e' ∈ S.erase e, x ∉ hexagon a b e') → col' x = col x := by
  obtain ⟨z₁, hz₁⟩ := id hZ₁
  obtain ⟨z₂, hz₂⟩ := id hZ₂
  have key : ∀ T : Finset G, T ⊆ S.erase e →
      ∃ col', Good a b c ((Z₁ ∪ Z₂ : Finset (G ⧸ D)) : Set (G ⧸ D)) T col' ∧
      (∀ e' ∈ T, ∀ x ∈ hexagon a b e', col' x = b) ∧
      ∀ x, (∀ e' ∈ T, x ∉ hexagon a b e') → col' x = col x := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨col, hG, by simp, fun _ _ => rfl⟩
    | insert e₁ T he ih =>
      intro hT
      obtain ⟨col', h', hb', ho'⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have he₁ := hT (Finset.mem_insert_self _ _)
      obtain ⟨f, hf1, hf2, hf3⟩ := h.free hZ₁ hZ₂ hS (fun e' => if e' = e₁ then 1 else 0)
        (fun e' => if e' = e₁ then 2 else 0)
      have h3 := hf3 e₁ (Finset.mem_of_mem_erase he₁)
      have h4 := hθ.tri e₁ he₁
      simp only [ite_true] at h3
      let F : G ⧸ D → ℚ := fun p => f p + (f z₂ - f z₁) * θ p
      have hF1 : ∀ p ∈ Z₁, F p = f z₂ := fun p hp => by
        simp only [F, hf1 p hp z₁ hz₁, h1 p hp]; ring
      have hF2 : ∀ p ∈ Z₂, F p = f z₂ := fun p hp => by
        simp only [F, hf2 p hp z₂ hz₂, h2 p hp]; ring
      have hFZ : ∀ p ∈ ((Z₁ ∪ Z₂ : Finset (G ⧸ D)) : Set (G ⧸ D)), F p = f z₂ := fun p hp => by
        rcases Finset.mem_union.1 (Finset.mem_coe.1 hp) with h | h
        exacts [hF1 p h, hF2 p h]
      have hFT : ∀ e' ∈ T, F (e' : G) = F (e' * a : G) ∧ F (e' : G) = F (e' * b * a : G) := by
        intro e' he'
        have h5 := hT (Finset.mem_insert_of_mem he')
        have h6 := hf3 e' (Finset.mem_of_mem_erase h5)
        have h7 := hθ.tri e' h5
        have hne : e' ≠ e₁ := fun h => he (h ▸ he')
        simp only [hne, ite_false] at h6
        simp only [F, ← h7.1, ← h7.2]
        constructor <;> linarith [h6.1, h6.2]
      have hne : F (e₁ : G) ≠ F (e₁ * a : G) ∧ F (e₁ : G) ≠ F (e₁ * b * a : G) ∧
          F (e₁ * a : G) ≠ F (e₁ * b * a : G) := by
        simp only [F, ← h4.1, ← h4.2]
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith [h3.1, h3.2]
      obtain ⟨col'', h'', hb'', ho''⟩ := H.insert_col I hcD h' e₁ F ⟨fun x hx y hy =>
          (hFZ x hx).trans (hFZ y hy).symm, hFT⟩ hne.1 hne.2.1 hne.2.2
      refine ⟨col'', h'', fun e' he' x hx => ?_, fun x hx => ?_⟩
      · by_cases hx' : x ∈ hexagon a b e₁
        · exact hb'' x (mem_hexagon.1 hx')
        · rcases Finset.mem_insert.1 he' with rfl | he'
          · exact absurd hx hx'
          · rw [ho'' x fun h => hx' (mem_hexagon.2 h)]; exact hb' e' he' x hx
      · rw [ho'' x fun h => hx e₁ (Finset.mem_insert_self _ _) (mem_hexagon.2 h)]
        exact ho' x fun e' he' => hx e' (Finset.mem_insert_of_mem he')
  exact key _ subset_rfl

/-- A sign for each element of a bipartite graph. -/
lemma sign_flip {χ : G →* ℤˣ} {s : G} (hs : χ s = -1) (x : G) : χ (x * s) = 1 ↔ ¬ χ x = 1 := by
  rw [map_mul, hs]
  rcases Int.units_eq_one_or (χ x) with h | h <;> rw [h] <;> decide

lemma flip_one {p q : Prop} : (¬ p ↔ q) ↔ ¬ (p ↔ q) := by
  by_cases p <;> by_cases q <;> simp_all

lemma flip_props {p q r s : Prop} (h : (p ↔ q) ↔ ¬ (r ↔ s)) : (¬ p ↔ q) ↔ ¬ (¬ r ↔ s) := by
  by_cases p <;> by_cases q <;> by_cases r <;> by_cases s <;> simp_all

open Classical in
/-- **Loops of either parity.** A closed walk has been toggled, which leaves one cycle through all
its points `Z₁ ∪ Z₂`; the edges left out at the points of `Z₁` are `b`-edges, at the points of `Z₂`
they are `c`-edges. The triples of `S` avoid the hexagons on the walk, and they are a forest that
joins everything after `Z₁` and `Z₂` are contracted to two points. Then there is a Hamilton
cycle. -/
theorem two_points [Fintype G] (H : Hex a b D) (I : Invs a b c)
    (hD : D = Subgroup.closure {b, c}) {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) {Z₁ Z₂ : Finset (G ⧸ D)} (hZ₁ : Z₁.Nonempty) (hZ₂ : Z₂.Nonempty)
    (hZ : Disjoint Z₁ Z₂) {col : G → G}
    (hG : Good a b c ((Z₁ ∪ Z₂ : Finset (G ⧸ D)) : Set (G ⧸ D)) ∅ col)
    (hcol : ∀ g, col g ≠ a → ((g : G ⧸ D) ∈ Z₁ ∧ col g = b) ∨ ((g : G ⧸ D) ∈ Z₂ ∧ col g = c))
    {S : Finset G} (hfree : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col x = a)
    (h : JoinsTwo a b (Z₁ : Set (G ⧸ D)) Z₂ S)
    (hS : 2 * S.card + Z₁.card + Z₂.card = Nat.card (G ⧸ D) + 1) :
    ∃ col', Valid a b c col' ∧ ∀ x, (fac a b c col').Reachable 1 x := by
  have hbD : b ∈ D := H.b_mem
  have hcD : c ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  obtain ⟨e, he, θ, hθ, h01, h1, h2⟩ := h.exists_separating hZ₁ hZ₂ hZ hS
  obtain ⟨col₁, hG₁, hin, hout⟩ := h.switch H I hcD hZ₁ hZ₂ hS hθ h1 h2 hG
  obtain ⟨Q, hQ⟩ := hG₁.exists_rel hD I
  obtain ⟨z₁, hz₁⟩ := id hZ₁
  obtain ⟨z₂, hz₂⟩ := id hZ₂
  -- everything on one cycle goes together
  have hQZ : ∀ x ∈ Z₁ ∪ Z₂, ∀ y ∈ Z₁ ∪ Z₂, Q x y := by
    intro x hx y hy
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k', rfl⟩ := QuotientGroup.mk_surjective y
    exact (hQ _ _).2 (hG₁.rZ k k' (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy))
  have hQT : ∀ e' ∈ S.erase e, Q (e' : G) (e' * a : G) ∧ Q (e' : G) (e' * b * a : G) :=
    fun e' he' => ⟨(hQ _ _).2 (hG₁.rT e' he').1, (hQ _ _).2 (hG₁.rT e' he').2⟩
  -- a function that is constant on the triple of `e` too is constant
  have hconst : ∀ F : G ⧸ D → ℚ, TwoFlat a b Z₁ Z₂ (S.erase e) F → ∀ g ∈ hexagon a b e,
      F (g : G) = F (g * a : G) → F (g : G) = F (g * b * a : G) → ∀ x y, F x = F y := by
    intro F hF g hg h3 h4
    refine h.const ⟨hF.z₁, hF.z₂, fun e' he' => ?_⟩
    by_cases hee : e' = e
    · subst hee
      have h5 := hexagon_symm' H hg
      have h6 := hexagon_const H h5 h3 h4
      have h7 := hexagon_const H (hexagon_a H h5) h3 h4
      have h8 : e' * b * a ∈ hexagon a b g := hexagon_a H (hexagon_eq H h5
        (mem_hexagon.2 (by simp)))
      have h9 := hexagon_const H h8 h3 h4
      exact ⟨h6.trans h7.symm, h6.trans h9.symm⟩
    · exact hF.tri e' (Finset.mem_erase.2 ⟨hee, he'⟩)
  have hflat : ∀ F : G ⧸ D → ℚ, (∀ x y, Q x y → F x = F y) → TwoFlat a b Z₁ Z₂ (S.erase e) F :=
    fun F hF => ⟨fun x hx y hy => hF _ _ (hQZ x (Finset.mem_union_left _ hx) y
        (Finset.mem_union_left _ hy)),
      fun x hx y hy => hF _ _ (hQZ x (Finset.mem_union_right _ hx) y
        (Finset.mem_union_right _ hy)),
      fun e' he' => ⟨hF _ _ (hQT e' he').1, hF _ _ (hQT e' he').2⟩⟩
  -- `θ` cannot be corrected by such a function
  have hθne : ∀ F : G ⧸ D → ℚ, (∀ x y, Q x y → F x = F y) → ∀ g ∈ hexagon a b e,
      ¬ (θ (g : G) = F (g : G) ∧ θ (g * a : G) = F (g * a : G) ∧
        θ (g * b * a : G) = F (g * b * a : G)) := by
    rintro F hF g hg ⟨h3, h4, h5⟩
    have h6 := hflat F hF
    have h7 := hconst (fun p => θ p - F p) ⟨fun x hx y hy => by
        rw [hθ.z₁ x hx y hy, h6.z₁ x hx y hy], fun x hx y hy => by
        rw [hθ.z₂ x hx y hy, h6.z₂ x hx y hy], fun e' he' => ⟨by
        rw [(hθ.tri e' he').1, (h6.tri e' he').1], by
        rw [(hθ.tri e' he').2, (h6.tri e' he').2]⟩⟩ g hg (by simp [h3, h4]) (by simp [h3, h5]) z₁ z₂
    have h8 := hF _ _ (hQZ z₁ (Finset.mem_union_left _ hz₁) z₂ (Finset.mem_union_right _ hz₂))
    simp only [h1 z₁ hz₁, h2 z₂ hz₂, h8] at h7
    linarith
  let cl : G ⧸ D → G ⧸ D → ℚ := fun p x => if Q p x then 1 else 0
  have hcl : ∀ p x y, Q x y → cl p x = cl p y := by
    intro p x y hxy
    have : Q p x ↔ Q p y := ⟨fun h => Q.trans h hxy, fun h => Q.trans h (Q.symm hxy)⟩
    simp only [cl, this]
  have hself : ∀ p, cl p p = 1 := fun p => by simp only [cl, Q.refl p, ite_true]
  by_cases hall : Q (e : G) (e * a : G) ∧ Q (e : G) (e * b * a : G)
  · -- everything is on one cycle already
    refine ⟨col₁, hG₁.valid, fun x => (hQ _ _).1 (h Q (fun x hx y hy => hQZ x
      (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)) (fun x hx y hy => hQZ x
      (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)) (fun e' he' => ?_) _ _)⟩
    by_cases hee : e' = e
    · rw [hee]; exact hall
    · exact hQT e' (Finset.mem_erase.2 ⟨hee, he'⟩)
  -- two of the three points are on one cycle
  obtain ⟨g, hge, hg1, hg2⟩ : ∃ g ∈ hexagon a b e, Q (g : G) (g * a : G) ∧
      ¬ Q (g : G) (g * b * a : G) := by
    by_cases h3 : Q (e : G) (e * a : G)
    · exact ⟨e, mem_hexagon_self e, h3, fun h4 => hall ⟨h3, h4⟩⟩
    by_cases h4 : Q (e : G) (e * b * a : G)
    · refine ⟨e * b, mem_hexagon.2 (by simp), by rwa [H.pb], fun h5 => h3 ?_⟩
      rwa [H.pb, H.bb] at h5
    by_cases h5 : Q (e * a : G) (e * b * a : G)
    · refine ⟨e * a * b, mem_hexagon.2 (by simp), by rwa [H.pb, H.paba], fun h6 => h3 ?_⟩
      rw [H.pb, H.bb, H.aa] at h6
      exact Q.symm h6
    exfalso
    refine hθne (fun p => θ (e : G) * cl (e : G) p + θ (e * a : G) * cl (e * a : G) p +
      θ (e * b * a : G) * cl (e * b * a : G) p) (fun x y hxy => by
        simp only [hcl _ x y hxy]) e (mem_hexagon_self e) ⟨?_, ?_, ?_⟩
    all_goals
      have h3' : ¬ Q (e * a : G) (e : G) := fun h => h3 (Q.symm h)
      have h4' : ¬ Q (e * b * a : G) (e : G) := fun h => h4 (Q.symm h)
      have h5' : ¬ Q (e * b * a : G) (e * a : G) := fun h => h5 (Q.symm h)
      beta_reduce
      simp only [hself]
      simp only [cl, h3, h4, h5, h3', h4', h5', ite_false]
      ring
  have hθg : θ (g : G) ≠ θ (g * a : G) := by
    intro h3
    refine hθne (fun p => θ (g : G) * cl (g : G) p + θ (g * b * a : G) * cl (g * b * a : G) p)
      (fun x y hxy => by simp only [hcl _ x y hxy]) g hge ⟨?_, ?_, ?_⟩
    · have h4 : ¬ Q (g * b * a : G) (g : G) := fun h => hg2 (Q.symm h)
      beta_reduce
      rw [hself]
      simp only [cl, h4, ite_false]
      ring
    · have h4 : ¬ Q (g * b * a : G) (g * a : G) := fun h => hg2 (Q.symm (Q.trans h (Q.symm hg1)))
      simp [cl, h4, hg1, h3]
    · simp [cl, hg2]
  have htwo : ∀ x : G, Q (g : G) (x : G) ∨ Q (g * b * a : G) (x : G) := by
    intro x
    have h3 := hconst (fun p => if Q (g : G) p ∨ Q (g * b * a : G) p then 1 else 0)
      (hflat _ fun x y hxy => by
        have h4 : ∀ p, Q p x ↔ Q p y := fun p =>
          ⟨fun h => Q.trans h hxy, fun h => Q.trans h (Q.symm hxy)⟩
        simp only [h4]) g hge (by simp [hg1]) (by simp) (g : G) (x : G)
    by_contra h4
    simp [h4] at h3
  -- the hexagon of `e` is untouched
  have hθhex : ∀ e' ∈ S.erase e, ∀ x ∈ hexagon a b e', θ (x : G) = θ (e' : G) :=
    fun e' he' x hx => hexagon_const H hx (hθ.tri e' he').1 (hθ.tri e' he').2
  have hOe : ∀ x ∈ hexagon a b g, col₁ x = a := by
    intro x hx
    have hx' := hexagon_eq H hge hx
    rw [hout x ?_]
    · exact hfree e he x hx'
    · intro e' he' hxe
      have hge' : g ∈ hexagon a b e' := hexagon_eq H hxe (hexagon_symm' H hx)
      have h3 := hθhex e' he' g hge'
      have h4 := hθhex e' he' (g * a) (hexagon_a H hge')
      exact hθg (h3.trans h4.symm)
  -- the direction of the cycles
  have haa : ∀ x : G, x * a * a = x := H.aa
  have hstep : ∀ x, col₁ x ≠ a → (((χ x = 1 ↔ θ (x : G) = 1) ↔ col₁ x = b) ↔
      ¬ ((χ (x * a) = 1 ↔ θ (x * a : G) = 1) ↔ col₁ (x * a) = b)) := by
    intro x hx
    rw [sign_flip xa]
    by_cases h3 : ∃ e' ∈ S.erase e, x ∈ hexagon a b e'
    · obtain ⟨e', he', h4⟩ := h3
      have h5 := hexagon_a H h4
      rw [hin e' he' x h4, hin e' he' _ h5, hθhex e' he' x h4, hθhex e' he' _ h5]
      tauto
    · push Not at h3
      have h4 : ∀ e' ∈ S.erase e, x * a ∉ hexagon a b e' := fun e' he' h5 =>
        h3 e' he' (by have := hexagon_a H h5; rwa [haa] at this)
      rw [hout x h3] at hx ⊢
      rw [hout _ h4]
      have h5 : col (x * a) ≠ a := by
        intro h6
        have h7 := (hG.valid (x * a)).2
        rw [h6, haa] at h7
        exact hx h7
      have key : ∀ y, col y ≠ a → (θ (y : G) = 1 ↔ col y = b) := by
        intro y hy
        rcases hcol y hy with ⟨h6, h7⟩ | ⟨h6, h7⟩
        · simp [h1 _ h6, h7]
        · simp [h2 _ h6, h7, I.bc.symm]
      rw [key x hx, key _ h5]
      tauto
  have hθb : ∀ x : G, θ (x * b : G) = θ (x : G) := fun x => by rw [H.pb]
  have hθc : ∀ x : G, θ (x * c : G) = θ (x : G) := fun x => by
    rw [QuotientGroup.mk_mul_of_mem x hcD]
  have fin : ∀ up : G → Prop, (∀ x, up (x * b) ↔ ¬ up x) → (∀ x, up (x * c) ↔ ¬ up x) →
      (∀ x, col₁ x ≠ a → ((up x ↔ col₁ x = b) ↔ ¬ (up (x * a) ↔ col₁ (x * a) = b))) →
      up g → up (g * a) → ∃ col', Valid a b c col' ∧ ∀ x, (fac a b c col').Reachable 1 x := by
    intro up u1 u2 u3 u4 u5
    refine (directed_of_up I hG₁.valid up u1 u2 u3).last_switch I H hOe ?_ ?_ ((hQ _ _).1 hg1)
      (fun h => hg2 ((hQ _ _).2 h)) fun x => (htwo x).imp (hQ _ _).1 (hQ _ _).1
    · have h3 := hOe g (mem_hexagon_self g)
      simp only [h3, u4, ite_true, I.ab.symm, ite_false]
    · have h3 := hOe (g * a) (hexagon_a H (mem_hexagon_self g))
      simp only [h3, u5, ite_true, I.ab.symm, ite_false]
  have hflip : (χ g = 1 ↔ θ (g : G) = 1) ↔ (χ (g * a) = 1 ↔ θ (g * a : G) = 1) := by
    rw [sign_flip xa]
    rcases h01 (g : G) with h3 | h3 <;> rcases h01 (g * a : G) with h4 | h4 <;>
      first
        | exact absurd (h3.trans h4.symm) hθg
        | (rw [h3, h4]; norm_num)
  by_cases hup : χ g = 1 ↔ θ (g : G) = 1
  · refine fin (fun x => χ x = 1 ↔ θ (x : G) = 1) (fun x => ?_) (fun x => ?_) hstep hup
      (hflip.1 hup)
    · rw [sign_flip xb, hθb]; exact flip_one
    · rw [sign_flip xc, hθc]; exact flip_one
  · refine fin (fun x => ¬ (χ x = 1 ↔ θ (x : G) = 1)) (fun x => ?_) (fun x => ?_)
      (fun x hx => ?_) hup (fun h => hup (hflip.2 h))
    · rw [sign_flip xb, hθb]; exact not_congr flip_one
    · rw [sign_flip xc, hθc]; exact not_congr flip_one
    · exact flip_props (hstep x hx)

end HardCase
