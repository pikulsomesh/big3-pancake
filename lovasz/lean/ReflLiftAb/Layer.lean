import ReflLiftAb.Main

/-! Lifting a forest in two halves. This is used when the walk and the quotient have different parity. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift Classical

universe u v

section
variable {Q : Type v} [Group Q] {a b : Q} {D : Subgroup Q}

/-- As `Pr`, and the two new corners are different. -/
def Pr2 (a b : Q) (D : Subgroup Q) : Set (Q ⧸ D) → List Q → Prop
  | C, [] => C = Set.univ
  | C, e :: E => ((e : Q) : Q ⧸ D) ∈ C ∧ ((e * a : Q) : Q ⧸ D) ∉ C ∧ ((e * b * a : Q) : Q ⧸ D) ∉ C ∧
      ((e * a : Q) : Q ⧸ D) ≠ (e * b * a : Q) ∧ Pr2 a b D (C ∪ cor a b D e) E

lemma Pr2.pr : ∀ {E : List Q} {C : Set (Q ⧸ D)}, Pr2 a b D C E → Pr a b D C E
  | [], _, h => h
  | _ :: _, _, ⟨h1, h2, h3, _, h4⟩ => ⟨h1, h2, h3, h4.pr⟩

/-- A forest in order. -/
lemma order [Finite Q] (H : Hex a b D) : ∀ (n : ℕ) (S : Finset Q) (U : Set (Q ⧸ D)), S.card = n → U.Nonempty →
    JoinsAll a b U S → Nat.card (Q ⧸ D) = U.ncard + 2 * n → ∃ E : List Q, E.length = n ∧ Pr2 a b D U E := by
  intro n
  induction n with
  | zero =>
    intro S U hn hU hS hc
    refine ⟨[], rfl, ?_⟩
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
    rw [Set.ncard_univ]; omega
  | succ n ih =>
    intro S U hn hU hS hc
    have h0 : U ≠ Set.univ := fun h => by rw [h, Set.ncard_univ] at hc; omega
    obtain ⟨e, he, e', h1, h2, -, h3⟩ := exists_step H hU hS h0
    have c1 : (S.erase e).card = n := by rw [Finset.card_erase_of_mem he]; omega
    have h4 := card_le H n _ _ c1 (hU.mono Set.subset_union_left) h3
    have h5 := card_add (a := a) (b := b) h2
    rw [← h1] at h4 h3
    obtain ⟨E, e1, e2⟩ := ih _ _ c1 (hU.mono Set.subset_union_left) h3 (by omega)
    refine ⟨e' :: E, by rw [List.length_cons, e1], h2, fun h => ?_, fun h => ?_, fun h => ?_, e2⟩
    · have := h5.2 (Or.inl h); omega
    · have := h5.2 (Or.inr h); omega
    · have h6 : U ∪ cor a b D e' ⊆ insert ((e' * b * a : Q) : Q ⧸ D) U := by
        rintro x (hx | hx | hx | hx)
        · exact Or.inr hx
        · exact Or.inr (hx ▸ h2)
        · exact Or.inl (hx.trans h)
        · exact Or.inl hx
      have h7 := (Set.ncard_le_ncard h6 (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
      omega
end

section
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {a b : G} {D : Subgroup G} {φ : G →* Q}

/-- The points above one point. -/
abbrev Fb (φ : G →* Q) (D : Subgroup G) (p : Q ⧸ D.map φ) : Set (G ⧸ D) := down φ D ⁻¹' {p}

/-- Some triple joins the three points. -/
def Tr (a b : G) (D : Subgroup G) (x y z : G ⧸ D) : Prop :=
  ∃ g : G, ∀ R : Setoid (G ⧸ D), R (g : G) (g * a : G) ∧ R (g : G) (g * b * a : G) → R x y ∧ R x z

lemma Tr.of {g : G} {x y z : G ⧸ D} (h1 : (g : G ⧸ D) = x) (h2 : ((g * a : G) : G ⧸ D) = y)
    (h3 : ((g * b * a : G) : G ⧸ D) = z) : Tr a b D x y z := by
  subst h1 h2 h3; exact ⟨g, fun _ h => h⟩

lemma bij_of_surj {H X : Type u} [Finite H] [Finite X] {f : H → X} (hf : Function.Surjective f) (h : Nat.card H ≤ Nat.card X) :
    Function.Bijective f := by
  have := Fintype.ofFinite H; have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact (Fintype.bijective_iff_surjective_and_card f).2 ⟨hf, le_antisymm h (Fintype.card_le_of_surjective f hf)⟩

/-- The lifts through one point match the points above the other two corners. -/
lemma matching [Finite G] (H : Hex a b D) (hφ : Function.Surjective φ) (hN : Two a D φ)
    (hc : Nat.card ↥(φ.ker ⊓ D) ≤ deg φ D) {q : G ⧸ D} {e : Q} (h : down φ D q = (e : Q)) :
    ∃ β : ↥(Fb φ D (e * φ a : Q)) ≃ ↥(Fb φ D (e * φ b * φ a : Q)), ∀ x, Tr a b D q x.1 (β x).1 := by
  obtain ⟨g, rfl, hg⟩ := lift_mem h
  have hk : ∀ n : ↥(φ.ker ⊓ D), φ n.1 = 1 := fun n => MonoidHom.mem_ker.1 n.2.1
  let A : ↥(φ.ker ⊓ D) → ↥(Fb φ D (e * φ a : Q)) := fun n => ⟨((g * n.1 * a : G) : G ⧸ D), by
    change down φ D _ = _; rw [down_mk, map_mul, map_mul, hk, mul_one, hg]⟩
  let B : ↥(φ.ker ⊓ D) → ↥(Fb φ D (e * φ b * φ a : Q)) := fun n => ⟨((g * n.1 * b * a : G) : G ⧸ D), by
    change down φ D _ = _; rw [down_mk, map_mul, map_mul, map_mul, hk, mul_one, hg]⟩
  have hA : Function.Bijective A := by
    refine bij_of_surj ?_ (by rw [Nat.card_coe_set_eq, card_above hφ]; exact hc)
    rintro ⟨q', hq'⟩
    obtain ⟨z, rfl, hz⟩ := lift_mem (show down φ D q' = _ from hq')
    obtain ⟨x, hx, y, hy, hn⟩ := hN ((g * a)⁻¹ * z) (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hz, hg, inv_mul_cancel])
    have e1 : z = g * x * a * y := by
      rw [inv_mul_eq_iff_eq_mul] at hn
      rw [hn]; simp only [mul_assoc]; rw [← mul_assoc a a, H.a2, one_mul]
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change ((g * x * a : G) : G ⧸ D) = (z : G ⧸ D)
    rw [e1, QuotientGroup.mk_mul_of_mem _ hy.2]
  have hB : Function.Bijective B := by
    refine bij_of_surj ?_ (by rw [Nat.card_coe_set_eq, card_above hφ]; exact hc)
    rintro ⟨q', hq'⟩
    obtain ⟨z, rfl, hz⟩ := lift_mem (show down φ D q' = _ from hq')
    obtain ⟨x, hx, y, hy, hn⟩ := hN ((g * b * a)⁻¹ * z) (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, hz, hg, inv_mul_cancel])
    have e1 : z = g * (b * x * b) * b * a * y := by
      rw [inv_mul_eq_iff_eq_mul] at hn
      rw [hn]; simp only [mul_assoc]; rw [← mul_assoc a a, H.a2, one_mul, ← mul_assoc b b (a * y), H.b2, one_mul]
    refine ⟨⟨_, conj_b H hx⟩, Subtype.ext ?_⟩
    change ((g * (b * x * b) * b * a : G) : G ⧸ D) = (z : G ⧸ D)
    rw [e1, QuotientGroup.mk_mul_of_mem _ hy.2]
  refine ⟨(Equiv.ofBijective A hA).symm.trans (Equiv.ofBijective B hB), fun x => ?_⟩
  obtain ⟨n, rfl⟩ := hA.2 x
  refine Tr.of (g := g * n.1) (QuotientGroup.mk_mul_of_mem _ n.2.2) rfl ?_
  have h1 : (Equiv.ofBijective A hA).symm (A n) = n := (Equiv.ofBijective A hA).symm_apply_apply n
  rw [Equiv.trans_apply, h1]; rfl

lemma matching' [Finite G] (H : Hex a b D) (hφ : Function.Surjective φ) (hN : Two a D φ)
    (hc : Nat.card ↥(φ.ker ⊓ D) ≤ deg φ D) {q : G ⧸ D} {e : Q} (h : down φ D q = (e : Q)) {p₂ p₃ : Q ⧸ D.map φ}
    (h2 : ((e * φ a : Q) : Q ⧸ D.map φ) = p₂) (h3 : ((e * φ b * φ a : Q) : Q ⧸ D.map φ) = p₃) :
    ∃ β : ↥(Fb φ D p₂) ≃ ↥(Fb φ D p₃), ∀ x, Tr a b D q x.1 (β x).1 := by
  subst h2 h3; exact matching H hφ hN hc h

/-- A relation that contains a set of triples. -/
abbrev Gl (a b : G) (T : Finset G) (R : Setoid (G ⧸ D)) : Prop :=
  ∀ f ∈ T, R (f : G) (f * a : G) ∧ R (f : G) (f * b * a : G)

/-- Triples for a family. -/
lemma family [Finite G] {X : Set (G ⧸ D)} {f1 f2 f3 : ↥X → G ⧸ D} (h : ∀ x, Tr a b D (f1 x) (f2 x) (f3 x)) :
    ∃ T : Finset G, T.card ≤ X.ncard ∧ ∀ R : Setoid (G ⧸ D), Gl a b T R → ∀ x, R (f1 x) (f2 x) ∧ R (f1 x) (f3 x) := by
  choose g hg using h
  have := Fintype.ofFinite (G ⧸ D)
  have : Fintype ↥X := Fintype.ofFinite _
  refine ⟨Finset.univ.image g, ?_, fun R hR x => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · exact hg x R (hR (g x) (Finset.mem_image_of_mem g (Finset.mem_univ x)))

/-- **One part of each fibre.** The points of `L`, `j` of them above each new point, are joined to the anchors. Above `u₀`
the part is prescribed. -/
theorem layer [Finite G] (H : Hex a b D) (hφ : Function.Surjective φ) (hN : Two a D φ)
    (hc : Nat.card ↥(φ.ker ⊓ D) ≤ deg φ D) {j : ℕ} (hj : 0 < j) (hj' : j ≤ deg φ D) {u₀ : Q ⧸ D.map φ} {L₀ : Set (G ⧸ D)}
    (hL : L₀ ⊆ Fb φ D u₀) (hL' : L₀.ncard = j) : ∀ (E : List Q) (U : Set (Q ⧸ D.map φ)) (An : Set (G ⧸ D)),
    Pr2 (φ a) (φ b) (D.map φ) U E → (∀ p ∈ U, ∃ q ∈ An, down φ D q = p) →
    ∃ (T : Finset G) (L : Set (G ⧸ D)), T.card ≤ E.length * j ∧ (∀ p ∉ U, (L ∩ Fb φ D p).ncard = j) ∧
      (u₀ ∉ U → L ∩ Fb φ D u₀ = L₀) ∧ ∀ (R : Setoid (G ⧸ D)) (z : G ⧸ D), (∀ x ∈ An, R z x) → Gl a b T R →
        ∀ q ∈ L, R z q := by
  intro E
  induction E with
  | nil =>
    intro U An hU _
    have hU' : U = Set.univ := hU
    exact ⟨∅, ∅, by simp, fun p hp => absurd (hU' ▸ Set.mem_univ p) hp, fun hp => absurd (hU' ▸ Set.mem_univ _) hp,
      fun _ _ _ _ q hq => absurd hq (Set.notMem_empty q)⟩
  | cons e E ih =>
    rintro U An ⟨h1, h2, h3, hne, h4⟩ hA
    obtain ⟨q₀, hq₀, hd⟩ := hA _ h1
    obtain ⟨β, hβ⟩ := matching H hφ hN hc hd
    -- the part above `e a`
    obtain ⟨M, hM, hM1, hM2⟩ : ∃ M : Set ↥(Fb φ D (e * φ a : Q)), M.ncard = j ∧
        (u₀ = (e * φ a : Q) → Subtype.val '' M = L₀) ∧
        (u₀ = (e * φ b * φ a : Q) → (fun x => (β x).1) '' M = L₀) := by
      have hfib : ∀ p, Nat.card ↥(Fb φ D p) = deg φ D := fun p => by rw [Nat.card_coe_set_eq, card_above hφ]
      by_cases k1 : u₀ = (e * φ a : Q)
      · subst k1
        have e1 : Subtype.val '' (Subtype.val ⁻¹' L₀ : Set ↥(Fb φ D (e * φ a : Q))) = L₀ := by
          rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 hL]
        refine ⟨Subtype.val ⁻¹' L₀, ?_, fun _ => e1, fun h => absurd h hne⟩
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, e1, hL']
      · by_cases k2 : u₀ = (e * φ b * φ a : Q)
        · subst k2
          have e1 : (fun x => (β x).1) '' ((fun x => (β x).1) ⁻¹' L₀) = L₀ := by
            refine Set.image_preimage_eq_of_subset fun y hy => ?_
            exact ⟨β.symm ⟨y, hL hy⟩, by simp⟩
          refine ⟨(fun x => (β x).1) ⁻¹' L₀, ?_, fun h => absurd h k1, fun _ => e1⟩
          rw [← Set.ncard_image_of_injective _ (Subtype.val_injective.comp β.injective)]
          change ((fun x => (β x).1) '' _).ncard = j
          rw [e1, hL']
        · obtain ⟨M, -, hM⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set ↥(Fb φ D (e * φ a : Q)))) (n := j)
            (by rw [Set.ncard_univ, hfib]; exact hj')
          exact ⟨M, hM, fun h => absurd h k1, fun h => absurd h k2⟩
    set L₁ : Set (G ⧸ D) := Subtype.val '' M ∪ (fun x => (β x).1) '' M with hL₁
    have a1 : L₁ ∩ Fb φ D (e * φ a : Q) = Subtype.val '' M := by
      ext x; constructor
      · rintro ⟨hx | ⟨y, -, rfl⟩, hx'⟩
        · exact hx
        · exact absurd (hx'.symm.trans (β y).2) hne
      · exact fun hx => ⟨Or.inl hx, by obtain ⟨y, -, rfl⟩ := hx; exact y.2⟩
    have a2 : L₁ ∩ Fb φ D (e * φ b * φ a : Q) = (fun x => (β x).1) '' M := by
      ext x; constructor
      · rintro ⟨⟨y, -, rfl⟩ | hx, hx'⟩
        · exact absurd (y.2.symm.trans hx') hne
        · exact hx
      · exact fun hx => ⟨Or.inr hx, by obtain ⟨y, -, rfl⟩ := hx; exact (β y).2⟩
    have n1 : (L₁ ∩ Fb φ D (e * φ a : Q)).ncard = j := by
      rw [a1, Set.ncard_image_of_injective _ Subtype.val_injective, hM]
    have n2 : (L₁ ∩ Fb φ D (e * φ b * φ a : Q)).ncard = j := by
      rw [a2]
      change ((Subtype.val ∘ β) '' M).ncard = j
      rw [Set.ncard_image_of_injective _ (Subtype.val_injective.comp β.injective), hM]
    obtain ⟨T₁, t1, t2⟩ := family (a := a) (b := b) (X := Subtype.val '' M)
      (f1 := fun _ => q₀) (f2 := fun x => x.1) (f3 := fun x => (β ⟨x.1, by obtain ⟨y, -, h⟩ := x.2; rw [← h]; exact y.2⟩).1)
      (fun x => hβ ⟨x.1, _⟩)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, hM] at t1
    obtain ⟨T₂, L₂, s1, s2, s3, s4⟩ := ih _ (An ∪ L₁) h4 (by
      rintro p (hp | hp | hp | hp)
      · obtain ⟨q, hq, h⟩ := hA p hp; exact ⟨q, Or.inl hq, h⟩
      · obtain ⟨q, hq, h⟩ := hA _ h1; exact ⟨q, Or.inl hq, h.trans hp.symm⟩
      · obtain ⟨q, hq⟩ := (Set.ncard_pos (Set.toFinite _)).1 (by rw [n1]; exact hj)
        exact ⟨q, Or.inr hq.1, hq.2.trans hp.symm⟩
      · obtain ⟨q, hq⟩ := (Set.ncard_pos (Set.toFinite _)).1 (by rw [n2]; exact hj)
        exact ⟨q, Or.inr hq.1, hq.2.trans hp.symm⟩)
    set C := U ∪ cor (φ a) (φ b) (D.map φ) e with hC
    have hL₁C : ∀ x ∈ L₁, down φ D x ∈ C := by
      rintro x (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl y.2))
      · exact Or.inr (Or.inr (Or.inr (β y).2))
    have b1 : ∀ p ∉ C, (L₁ ∪ {x ∈ L₂ | down φ D x ∉ C}) ∩ Fb φ D p = L₂ ∩ Fb φ D p := fun p hp => by
      ext x; constructor
      · rintro ⟨hx | hx, hx'⟩
        · exact absurd (hL₁C x hx) (by rw [show down φ D x = p from hx']; exact hp)
        · exact ⟨hx.1, hx'⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨Or.inr ⟨hx, by rw [show down φ D x = p from hx']; exact hp⟩, hx'⟩
    have b2 : ∀ p ∈ C, (L₁ ∪ {x ∈ L₂ | down φ D x ∉ C}) ∩ Fb φ D p = L₁ ∩ Fb φ D p := fun p hp => by
      ext x; constructor
      · rintro ⟨hx | hx, hx'⟩
        · exact ⟨hx, hx'⟩
        · exact absurd hp (by rw [← show down φ D x = p from hx']; exact hx.2)
      · rintro ⟨hx, hx'⟩; exact ⟨Or.inl hx, hx'⟩
    have hcase : ∀ p ∉ U, p ∈ C → p = (e * φ a : Q) ∨ p = (e * φ b * φ a : Q) := by
      rintro p hp (h | h | h | h)
      exacts [absurd h hp, absurd (h ▸ h1) hp, Or.inl h, Or.inr h]
    refine ⟨T₁ ∪ T₂, L₁ ∪ {x ∈ L₂ | down φ D x ∉ C}, ?_, fun p hp => ?_, fun hp => ?_, fun R z hR hT => ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      rw [List.length_cons, Nat.succ_mul]; omega
    · by_cases hpC : p ∈ C
      · rw [b2 p hpC]
        rcases hcase p hp hpC with rfl | rfl
        exacts [n1, n2]
      · rw [b1 p hpC]; exact s2 p hpC
    · by_cases hpC : u₀ ∈ C
      · rw [b2 _ hpC]
        rcases hcase _ hp hpC with h | h
        · rw [h, a1, hM1 h]
        · rw [h, a2, hM2 h]
      · rw [b1 _ hpC]; exact s3 hpC
    · have k := t2 R fun f hf => hT f (Finset.mem_union_left _ hf)
      have k1 : ∀ x ∈ L₁, R z x := by
        rintro x (hx | ⟨y, hy, rfl⟩)
        · exact R.trans (hR _ hq₀) (k ⟨x, hx⟩).1
        · exact R.trans (hR _ hq₀) (k ⟨y.1, y, hy, rfl⟩).2
      rintro q (hq | ⟨hq, -⟩)
      · exact k1 q hq
      · exact s4 R z (by rintro x (hx | hx); exacts [hR x hx, k1 x hx])
          (fun f hf => hT f (Finset.mem_union_right _ hf)) q hq

/-- The points that are left in two fibres, over the third corner. -/
lemma rest [Finite G] (H : Hex a b D) (hN : Two a D φ) {e : Q} {X Y : Set (G ⧸ D)}
    (hX : X ⊆ Fb φ D (e * φ a : Q)) (hY : Y ⊆ Fb φ D (e * φ b * φ a : Q)) (hXY : X.ncard = Y.ncard) :
    ∃ T : Finset G, T.card ≤ X.ncard ∧ ∀ (R : Setoid (G ⧸ D)) (z : G ⧸ D), (∀ q, down φ D q = (e : Q) → R z q) →
      Gl a b T R → ∀ q, q ∈ X ∨ q ∈ Y → R z q := by
  obtain ⟨F⟩ : Nonempty (↥X ≃ ↥Y) := Finite.card_eq.1 (by rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hXY])
  choose f f1 f2 f3 using fun x : ↥X => latin H hN (hX x.2) (hY (F x).2)
  obtain ⟨T, t1, t2⟩ := family (a := a) (b := b) (X := X) (f1 := fun x => (f x : G)) (f2 := fun x => x.1)
    (f3 := fun x => (F x).1) (fun x => Tr.of rfl (f2 x) (f3 x))
  refine ⟨T, t1, fun R z hz hT q hq => ?_⟩
  rcases hq with hq | hq
  · exact R.trans (hz _ (f1 ⟨q, hq⟩)) (t2 R hT ⟨q, hq⟩).1
  · have := (t2 R hT (F.symm ⟨q, hq⟩)).2
    simp only [Equiv.apply_symm_apply] at this
    exact R.trans (hz _ (f1 _)) this
end

end ReflLiftAb
