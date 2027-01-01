import ShortRel.Lift

/-! Lifting a forest of triples from `G/N` to `G`, when `N = (N ∩ D)(N ∩ aDa)`. Each triple is lifted `|N ∩ D|` times,
always through one chosen point above its old corner. -/

namespace ReflLiftAb

open HardCase ShortRel Classical

universe u v

section
variable {Q : Type v} [Group Q] {a b : Q} {D : Subgroup Q}

/-- The corners of the triple of `e`. -/
def cor (a b : Q) (D : Subgroup Q) (e : Q) : Set (Q ⧸ D) := {((e : Q) : Q ⧸ D), ((e * a : Q) : Q ⧸ D), ((e * b * a : Q) : Q ⧸ D)}

/-- Any corner may be the first one. -/
lemma rot (H : Hex a b D) {e : Q} {p : Q ⧸ D} (h : p ∈ cor a b D e) :
    ∃ e' : Q, ((e' : Q) : Q ⧸ D) = p ∧ cor a b D e' = cor a b D e := by
  have h1 : ((e * a * b : Q) : Q ⧸ D) = (e * a : Q) := H.pb _
  have h2 : ((e * b * a * b : Q) : Q ⧸ D) = (e * b * a : Q) := H.pb _
  have h3 : ((e * b : Q) : Q ⧸ D) = (e : Q) := H.pb _
  rcases h with rfl | rfl | h
  · exact ⟨e, rfl, rfl⟩
  · refine ⟨e * a * b, h1, ?_⟩
    have e1 : ((e * a * b * a : Q) : Q ⧸ D) = (e * b * a : Q) := by rw [H.aba]; exact h2
    have e2 : ((e * a * b * b * a : Q) : Q ⧸ D) = (e : Q) := by rw [H.bb, H.aa]
    unfold cor
    rw [e1, e2, h1]
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · rw [Set.mem_singleton_iff] at h
    subst h
    refine ⟨e * b * a, rfl, ?_⟩
    have e1 : ((e * b * a * a : Q) : Q ⧸ D) = (e : Q) := by rw [H.aa]; exact h3
    have e2 : ((e * b * a * b * a : Q) : Q ⧸ D) = (e * a : Q) := by rw [H.aba, H.bb]; exact h1
    unfold cor
    rw [e1, e2]
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

lemma cor_rel {R : Setoid (Q ⧸ D)} {e : Q} : (R (e : Q) (e * a : Q) ∧ R (e : Q) (e * b * a : Q)) ↔
    ∀ x ∈ cor a b D e, ∀ y ∈ cor a b D e, R x y := by
  constructor
  · rintro ⟨h1, h2⟩
    have key : ∀ x ∈ cor a b D e, R (e : Q) x := by
      rintro x (rfl | rfl | h)
      exacts [R.refl _, h1, by rw [Set.mem_singleton_iff] at h; subst h; exact h2]
    exact fun x hx y hy => R.trans (R.symm (key x hx)) (key y hy)
  · exact fun h => ⟨h _ (Or.inl rfl) _ (Or.inr (Or.inl rfl)), h _ (Or.inl rfl) _ (Or.inr (Or.inr rfl))⟩

/-- One step: a triple of `S` with one corner in `U` and one outside. -/
lemma exists_step (H : Hex a b D) {U : Set (Q ⧸ D)} {S : Finset Q} (hU : U.Nonempty) (hS : JoinsAll a b U S)
    (hne : U ≠ Set.univ) : ∃ e ∈ S, ∃ e' : Q, cor a b D e' = cor a b D e ∧ ((e' : Q) : Q ⧸ D) ∈ U ∧
      ¬ (((e' * a : Q) : Q ⧸ D) ∈ U ∧ ((e' * b * a : Q) : Q ⧸ D) ∈ U) ∧ JoinsAll a b (U ∪ cor a b D e) (S.erase e) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ e ∈ S, ∀ x ∈ cor a b D e, x ∈ U → ∀ y ∈ cor a b D e, y ∈ U := by
    intro e he x hx hxU y hy
    obtain ⟨e', h1, h2⟩ := rot H hx
    by_contra hyU
    refine hcon e he e' h2 (by rwa [h1]) ?_ ?_
    · intro h3 h4
      rw [← h2] at hy
      rcases hy with rfl | rfl | hy
      · exact hyU (by rwa [h1])
      · exact hyU h3
      · rw [Set.mem_singleton_iff] at hy; subst hy; exact hyU h4
    · intro R hR
      refine hS R ⟨fun p hp q hq => hR.1 p (Or.inl hp) q (Or.inl hq), fun f hf => ?_⟩
      by_cases h : f = e
      · subst h; exact cor_rel.2 fun p hp q hq => hR.1 p (Or.inr hp) q (Or.inr hq)
      · exact hR.2 f (Finset.mem_erase.2 ⟨h, hf⟩)
  obtain ⟨p, hp⟩ := hU
  refine hne (Set.eq_univ_of_forall fun q => ?_)
  let R : Setoid (Q ⧸ D) := ⟨fun x y => x ∈ U ↔ y ∈ U, ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩⟩
  exact (hS R ⟨fun x hx y hy => iff_of_true hx hy, fun e he => cor_rel.2 fun x hx y hy =>
    ⟨fun h => key e he x hx h y hy, fun h => key e he y hy h x hx⟩⟩ p q).1 hp

lemma card_add [Finite Q] {U : Set (Q ⧸ D)} {e' : Q} (h : ((e' : Q) : Q ⧸ D) ∈ U) :
    (U ∪ cor a b D e').ncard ≤ U.ncard + 2 ∧ ((((e' * a : Q) : Q ⧸ D) ∈ U ∨ ((e' * b * a : Q) : Q ⧸ D) ∈ U) →
      (U ∪ cor a b D e').ncard ≤ U.ncard + 1) := by
  have e1 : U ∪ cor a b D e' = insert ((e' * a : Q) : Q ⧸ D) (insert ((e' * b * a : Q) : Q ⧸ D) U) := by
    ext x; simp only [cor, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h1 | h1 | h1 | h1)
      · tauto
      · subst h1; tauto
      · tauto
      · tauto
    · tauto
  rw [e1]
  have h1 := Set.ncard_insert_le ((e' * a : Q) : Q ⧸ D) (insert ((e' * b * a : Q) : Q ⧸ D) U)
  have h2 := Set.ncard_insert_le ((e' * b * a : Q) : Q ⧸ D) U
  refine ⟨by omega, ?_⟩
  rintro (h3 | h3)
  · rw [Set.insert_eq_of_mem (Set.mem_insert_of_mem _ h3)]; exact h2
  · rw [Set.insert_eq_of_mem h3]; exact Set.ncard_insert_le _ _

/-- A set of triples that joins everything is at least as large as a forest. -/
lemma card_le [Finite Q] (H : Hex a b D) : ∀ (n : ℕ) (S : Finset Q) (U : Set (Q ⧸ D)), S.card = n → U.Nonempty →
    JoinsAll a b U S → Nat.card (Q ⧸ D) ≤ U.ncard + 2 * n := by
  intro n
  induction n with
  | zero =>
    intro S U hn hU hS
    by_cases h : U = Set.univ
    · rw [h, Set.ncard_univ]; omega
    · obtain ⟨e, he, -⟩ := exists_step H hU hS h
      rw [Finset.card_eq_zero.1 hn] at he; simp at he
  | succ n ih =>
    intro S U hn hU hS
    by_cases h : U = Set.univ
    · rw [h, Set.ncard_univ]; omega
    · obtain ⟨e, he, e', h1, h2, -, h3⟩ := exists_step H hU hS h
      have h4 := ih _ _ (by rw [Finset.card_erase_of_mem he]; omega) (hU.mono Set.subset_union_left) h3
      have h5 := (card_add (a := a) (b := b) h2).1
      rw [h1] at h5
      omega
end

section
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {a b : G} {D : Subgroup G} {φ : G →* Q}

/-- `N = (N ∩ aDa)(N ∩ D)` for the kernel `N`. -/
def Two (a : G) (D : Subgroup G) (φ : G →* Q) : Prop :=
  ∀ n ∈ φ.ker, ∃ x ∈ φ.ker ⊓ D, ∃ y ∈ φ.ker ⊓ D, n = a * x * a * y

lemma Hex.map (H : Hex a b D) (φ : G →* Q) : Hex (φ a) (φ b) (D.map φ) :=
  ⟨by rw [← map_mul, H.a2, map_one], by rw [← map_mul, H.b2, map_one], by simp only [← map_mul, H.braid],
    Subgroup.mem_map_of_mem _ H.b_mem⟩

lemma lift_mem {q : G ⧸ D} {e : Q} (h : down φ D q = (e : Q)) :
    ∃ g : G, (g : G ⧸ D) = q ∧ φ g = e := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [down_mk, QuotientGroup.eq] at h
  obtain ⟨d, hd, h1⟩ := h
  exact ⟨g * d, QuotientGroup.mk_mul_of_mem _ hd, by rw [map_mul, h1, mul_inv_cancel_left]⟩

lemma conj_b (H : Hex a b D) {x : G} (hx : x ∈ φ.ker ⊓ D) : b * x * b ∈ φ.ker ⊓ D := by
  refine ⟨?_, D.mul_mem (D.mul_mem H.b_mem hx.2) H.b_mem⟩
  change _ ∈ φ.ker
  rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.1 hx.1, mul_one, ← map_mul, H.b2, map_one]

/-- The lifts of one triple through one point above its first corner reach all points above the other two. -/
lemma star [Finite G] (H : Hex a b D) (hN : Two a D φ) {q : G ⧸ D} {e : Q}
    (h : down φ D q = (e : Q)) : ∃ T : Finset G, T.card ≤ Nat.card ↥(φ.ker ⊓ D) ∧ ∀ R : Setoid (G ⧸ D),
      (∀ f ∈ T, R (f : G) (f * a : G) ∧ R (f : G) (f * b * a : G)) →
      ∀ q', down φ D q' = (e * φ a : Q) ∨ down φ D q' = (e * φ b * φ a : Q) → R q q' := by
  obtain ⟨g, rfl, hg⟩ := lift_mem h
  have : Fintype ↥(φ.ker ⊓ D) := Fintype.ofFinite _
  refine ⟨Finset.univ.image fun n : ↥(φ.ker ⊓ D) => g * n.1, ?_, fun R hR q' hq' => ?_⟩
  · rw [Nat.card_eq_fintype_card, ← Finset.card_univ]; exact Finset.card_image_le
  have hT : ∀ n ∈ φ.ker ⊓ D, R (g : G) (g * n * a : G) ∧ R (g : G) (g * n * b * a : G) := fun n hn => by
    have h1 := hR (g * n) (Finset.mem_image.2 ⟨⟨n, hn⟩, Finset.mem_univ _, rfl⟩)
    rwa [show ((g * n : G) : G ⧸ D) = g from QuotientGroup.mk_mul_of_mem _ hn.2] at h1
  rcases hq' with hq' | hq'
  · obtain ⟨z, rfl, hz⟩ := lift_mem hq'
    obtain ⟨x, hx, y, hy, hn⟩ := hN ((g * a)⁻¹ * z) (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hz, hg, inv_mul_cancel])
    have e1 : z = g * x * a * y := by
      rw [inv_mul_eq_iff_eq_mul] at hn
      rw [hn]; simp only [mul_assoc]; rw [← mul_assoc a a, H.a2, one_mul]
    rw [e1, QuotientGroup.mk_mul_of_mem _ hy.2]
    exact (hT x hx).1
  · obtain ⟨z, rfl, hz⟩ := lift_mem hq'
    obtain ⟨x, hx, y, hy, hn⟩ := hN ((g * b * a)⁻¹ * z) (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, hz, hg, inv_mul_cancel])
    have e1 : z = g * (b * x * b) * b * a * y := by
      rw [inv_mul_eq_iff_eq_mul] at hn
      rw [hn]; simp only [mul_assoc]; rw [← mul_assoc a a, H.a2, one_mul, ← mul_assoc b b (a * y), H.b2, one_mul]
    rw [e1, QuotientGroup.mk_mul_of_mem _ hy.2]
    exact (hT _ (conj_b H hx)).2

/-- **The lift of a forest.** `An` is a set of points of `G` above all points of `U`. If `S` is a forest of `Q` with `U`
contracted, there are at most `|S||N ∩ D|` triples of `G` that join all points not above `U` to `An`. -/
theorem forest [Finite G] [Finite Q] (H : Hex a b D) (hφ : Function.Surjective φ) (hN : Two a D φ) :
    ∀ (n : ℕ) (S : Finset Q) (U : Set (Q ⧸ D.map φ)) (An : Set (G ⧸ D)), S.card = n → U.Nonempty →
    JoinsAll (φ a) (φ b) U S → Nat.card (Q ⧸ D.map φ) = U.ncard + 2 * n →
    (∀ p ∈ U, ∃ q ∈ An, down φ D q = p) →
    ∃ T : Finset G, T.card ≤ n * Nat.card ↥(φ.ker ⊓ D) ∧ ∀ R : Setoid (G ⧸ D), (∀ x ∈ An, ∀ y ∈ An, R x y) →
      (∀ f ∈ T, R (f : G) (f * a : G) ∧ R (f : G) (f * b * a : G)) →
      ∀ q, down φ D q ∉ U → ∀ z ∈ An, R z q := by
  have Hq := Hex.map H φ
  intro n
  induction n with
  | zero =>
    intro S U An hn hU hS hc hA
    have h1 : U = Set.univ := by
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
      rw [Set.ncard_univ]; omega
    exact ⟨∅, by simp, fun R _ _ q hq => absurd (h1 ▸ Set.mem_univ _) hq⟩
  | succ n ih =>
    intro S U An hn hU hS hc hA
    have h0 : U ≠ Set.univ := fun h => by rw [h, Set.ncard_univ] at hc; omega
    obtain ⟨e, he, e', h1, h2, -, h3⟩ := exists_step Hq hU hS h0
    have c1 : (S.erase e).card = n := by rw [Finset.card_erase_of_mem he]; omega
    have h4 := card_le Hq n _ _ c1 (hU.mono Set.subset_union_left) h3
    have h5 := card_add (a := φ a) (b := φ b) h2
    rw [← h1] at h4 h3
    obtain ⟨q₀, hq₀, hd⟩ := hA _ h2
    obtain ⟨T₁, t1, t2⟩ := star H hN hd
    obtain ⟨T₂, t3, t4⟩ := ih (S.erase e) (U ∪ cor (φ a) (φ b) (D.map φ) e')
      (An ∪ {q | down φ D q ∈ cor (φ a) (φ b) (D.map φ) e' ∧ down φ D q ∉ U}) c1 (hU.mono Set.subset_union_left) h3
      (by omega) (by
        intro p hp
        by_cases hpU : p ∈ U
        · obtain ⟨q, hq, h⟩ := hA p hpU; exact ⟨q, Or.inl hq, h⟩
        · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
          obtain ⟨g, rfl⟩ := hφ x
          exact ⟨(g : G ⧸ D), Or.inr ⟨hp.resolve_left hpU, hpU⟩, rfl⟩)
    refine ⟨T₁ ∪ T₂, ?_, fun R hA' hR q hq z hz => ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      rw [Nat.succ_mul]; omega
    have k1 : ∀ x, down φ D x ∈ cor (φ a) (φ b) (D.map φ) e' → down φ D x ∉ U → ∀ z ∈ An, R z x := by
      intro x hx hxU z hz
      refine R.trans (hA' z hz q₀ hq₀) (t2 R (fun f hf => hR f (Finset.mem_union_left _ hf)) x ?_)
      rcases hx with hx | hx | hx
      · exact absurd (hx ▸ h2) hxU
      · exact Or.inl hx
      · exact Or.inr hx
    by_cases hqc : down φ D q ∈ cor (φ a) (φ b) (D.map φ) e'
    · exact k1 q hqc hq z hz
    refine t4 R ?_ (fun f hf => hR f (Finset.mem_union_right _ hf)) q (fun h => h.elim hq hqc) z (Or.inl hz)
    have k2 : ∀ x ∈ An ∪ {q | down φ D q ∈ cor (φ a) (φ b) (D.map φ) e' ∧ down φ D q ∉ U}, R q₀ x := by
      rintro x (hx | ⟨hx, hx'⟩)
      exacts [hA' _ hq₀ _ hx, k1 x hx hx' _ hq₀]
    exact fun x hx y hy => R.trans (R.symm (k2 x hx)) (k2 y hy)
end

end ReflLiftAb
