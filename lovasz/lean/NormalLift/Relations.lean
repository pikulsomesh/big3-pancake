import NormalLift.Exchange

/-! Relations of the core inside single triples. They cut the points into classes. The other triples
have rank at least two thirds of the number of classes they touch. -/

open Module Parity PathTheorem

namespace NormalLift

universe u v
variable {F : Type v} [Field F]

/-- If two values of a triple determine the third, for functions in `Z`, about half of the values
determine all of them. -/
lemma greedy {P C : Type*} [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C] (cls : P → C)
    (Z : Submodule F (P → F)) (Tr : P → P → P → Prop)
    (hne : ∀ a b c, Tr a b c → b ≠ c)
    (h1 : ∀ a b c, Tr a b c → ∀ f ∈ Z, f a = 0 → f b = 0 → f c = 0)
    (h2 : ∀ a b c, Tr a b c → ∀ f ∈ Z, f a = 0 → f c = 0 → f b = 0)
    (hconn : ∀ B : Finset P, (∀ a b c, Tr a b c → a ∈ B → b ∈ B ∧ c ∈ B) →
      ∀ p q, cls p = cls q → p ∈ B → q ∈ B) :
    2 * finrank F Z ≤ Fintype.card P + Fintype.card C := by
  classical
  let Q : Finset P → Finset P → Prop := fun A B =>
    (∀ f ∈ Z, (∀ a ∈ A, f a = 0) → ∀ b ∈ B, f b = 0) ∧ 2 * A.card ≤ B.card + (B.image cls).card
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun B => ∃ A, Q A B)
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, ∅, by simp [Q]⟩⟩
  obtain ⟨-, A, hA1, hA2⟩ := Finset.mem_filter.1 hB
  have hno : ∀ A' B', Q A' B' → B'.card ≤ B.card := fun A' B' h =>
    hmax B' (Finset.mem_filter.2 ⟨Finset.mem_univ _, A', h⟩)
  have hall : ∀ q, q ∈ B := by
    intro q
    by_contra hq
    by_cases hc : cls q ∈ B.image cls
    · obtain ⟨p, hp, hpq⟩ := Finset.mem_image.1 hc
      refine hq (hconn B (fun a b c hT ha => ?_) p q hpq hp)
      by_contra hcon
      have hZ1 := h1 a b c hT
      have hZ2 := h2 a b c hT
      by_cases hb : b ∈ B
      · have hc' : c ∉ B := fun h => hcon ⟨hb, h⟩
        have := hno A (insert c B) ⟨fun f hf h d hd => by
          rcases Finset.mem_insert.1 hd with rfl | hd
          · exact hZ1 f hf (hA1 f hf h a ha) (hA1 f hf h b hb)
          · exact hA1 f hf h d hd, by
          have := Finset.card_le_card (Finset.image_subset_image (f := cls)
            (Finset.subset_insert c B))
          rw [Finset.card_insert_of_notMem hc']; omega⟩
        rw [Finset.card_insert_of_notMem hc'] at this
        omega
      · have hcard : B.card + 1 ≤ (insert b (insert c B)).card := by
          rw [← Finset.card_insert_of_notMem hb]
          exact Finset.card_le_card (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
        have := hno (insert b A) (insert b (insert c B)) ⟨fun f hf h d hd => by
          have hA' : ∀ a ∈ A, f a = 0 := fun a ha => h a (Finset.mem_insert_of_mem ha)
          have hb' : f b = 0 := h b (Finset.mem_insert_self _ _)
          have ha' := hA1 f hf hA' a ha
          rcases Finset.mem_insert.1 hd with rfl | hd
          · exact hb'
          rcases Finset.mem_insert.1 hd with rfl | hd
          · exact hZ1 f hf ha' hb'
          · exact hA1 f hf hA' d hd, by
          have h3 := Finset.card_le_card (Finset.image_subset_image (f := cls)
            ((Finset.subset_insert c B).trans (Finset.subset_insert b _)))
          have h4 := Finset.card_insert_le b A
          by_cases hc' : c ∈ B
          · -- `f b` is already determined
            exfalso
            have := hno A (insert b B) ⟨fun f hf h d hd => by
              rcases Finset.mem_insert.1 hd with rfl | hd
              · exact hZ2 f hf (hA1 f hf h a ha) (hA1 f hf h c hc')
              · exact hA1 f hf h d hd, by
              have := Finset.card_le_card (Finset.image_subset_image (f := cls)
                (Finset.subset_insert b B))
              rw [Finset.card_insert_of_notMem hb]; omega⟩
            rw [Finset.card_insert_of_notMem hb] at this
            omega
          · have h5 : (insert b (insert c B)).card = B.card + 2 := by
              rw [Finset.card_insert_of_notMem (by simp [hne a b c hT, hb]),
                Finset.card_insert_of_notMem hc']
            omega⟩
        omega
    · have := hno (insert q A) (insert q B) ⟨fun f hf h d hd => by
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact h _ (Finset.mem_insert_self _ _)
        · exact hA1 f hf (fun a ha => h a (Finset.mem_insert_of_mem ha)) d hd, by
        have := Finset.card_insert_le q A
        rw [Finset.image_insert, Finset.card_insert_of_notMem hq, Finset.card_insert_of_notMem hc]
        omega⟩
      rw [Finset.card_insert_of_notMem hq] at this
      omega
  have h3 : finrank F Z ≤ A.card := by
    let L : Z →ₗ[F] (A → F) := LinearMap.pi fun q => (LinearMap.proj (q : P)).comp Z.subtype
    have hL : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro f hf
      exact Subtype.ext (funext fun p => hA1 f.1 f.2 (fun a ha => congrFun hf ⟨a, ha⟩) p (hall p))
    have := LinearMap.finrank_le_finrank_of_injective hL
    rwa [finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  have h4 := Finset.card_le_univ B
  have h5 := Finset.card_le_univ (B.image cls)
  omega

/-- Two vectors without a nonzero combination in `V` raise the dimension by two. -/
lemma add_two {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {V V' : Submodule F U}
    (hV : V ≤ V') {a b : U} (ha : a ∈ V') (hb : b ∈ V')
    (h : ∀ p q : F, p • a + q • b ∈ V → p = 0 ∧ q = 0) : finrank F V + 2 ≤ finrank F V' := by
  let L : F × F →ₗ[F] V' := LinearMap.codRestrict _ ((LinearMap.fst F F F).smulRight a +
      (LinearMap.snd F F F).smulRight b) fun x =>
        V'.add_mem (V'.smul_mem _ ha) (V'.smul_mem _ hb)
  let M : V × (F × F) →ₗ[F] V' := (Submodule.inclusion hV).comp (LinearMap.fst F _ _) +
      L.comp (LinearMap.snd F _ _)
  have hM : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨k, p, q⟩ h0
    have h1 : (k : U) + (p • a + q • b) = 0 := congrArg Subtype.val h0
    obtain ⟨rfl, rfl⟩ := h p q (by rw [eq_neg_of_add_eq_zero_right h1]; exact V.neg_mem k.2)
    have : k = 0 := Subtype.ext (by simpa using h1)
    rw [this]; rfl
  have := LinearMap.finrank_le_finrank_of_injective hM
  simpa using this

namespace TSys
variable {ι : Type*} {P : Type u} [Fintype ι] [Fintype P] {x y z : ι → P} (H : TSys x y z)

variable (F x y z) in
/-- Some combination of the two differences lies in the core. -/
def Tied (i : ι) : Prop := ∃ p q : F, ¬ (p = 0 ∧ q = 0) ∧
  p • dl (F := F) x y i + q • dl x z i ∈ K F x y z

variable (F x y z) in
/-- The relations of the core that live on single triples. -/
def K1 : Submodule F (Dual F (P → F)) := Submodule.span F
  {m | m ∈ K F x y z ∧ ∃ i, ∃ p q : F, m = p • dl (F := F) x y i + q • dl x z i}

omit [Fintype P] in
lemma K1_le : K1 F x y z ≤ K F x y z := Submodule.span_le.2 fun _ h => h.1

variable (F x y z) in
/-- Points joined by tied triples. -/
def cl : Setoid P := Relation.EqvGen.setoid fun p q => ∃ i, Tied F x y z i ∧
  (p = x i ∨ p = y i ∨ p = z i) ∧ (q = x i ∨ q = y i ∨ q = z i)

omit [Fintype P] in
lemma cl_tied {i : ι} (h : Tied F x y z i) :
    cl F x y z (x i) (y i) ∧ cl F x y z (x i) (z i) :=
  ⟨.rel _ _ ⟨i, h, by simp, by simp⟩, .rel _ _ ⟨i, h, by simp, by simp⟩⟩

lemma tied_sym {e : ι ≃ ι} {s : P ≃ P} (hx : ∀ i, x (e i) = s (x i)) (hy : ∀ i, y (e i) = s (y i))
    (hz : ∀ i, z (e i) = s (z i)) (i : ι) : Tied F x y z (e i) ↔ Tied F x y z i := by
  classical
  have key : ∀ (e : ι ≃ ι) (s : P ≃ P), (∀ i, x (e i) = s (x i)) → (∀ i, y (e i) = s (y i)) →
      (∀ i, z (e i) = s (z i)) → ∀ i, Tied F x y z (e i) → Tied F x y z i := by
    rintro e s hx hy hz i ⟨p, q, h, hm⟩
    refine ⟨p, q, h, ?_⟩
    have := (HardCase.dl_sym (F := F) e s hx hy hz).core_mem hm
    convert this using 1
    ext f; simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, hx, hy, hz]
  refine ⟨key e s hx hy hz i, fun h => key e.symm s.symm
      (fun i => by rw [Equiv.eq_symm_apply, ← hx, Equiv.apply_symm_apply])
      (fun i => by rw [Equiv.eq_symm_apply, ← hy, Equiv.apply_symm_apply])
      (fun i => by rw [Equiv.eq_symm_apply, ← hz, Equiv.apply_symm_apply]) (e i) ?_⟩
  rwa [Equiv.symm_apply_apply]

lemma cl_sym {e : ι ≃ ι} {s : P ≃ P} (hx : ∀ i, x (e i) = s (x i)) (hy : ∀ i, y (e i) = s (y i))
    (hz : ∀ i, z (e i) = s (z i)) {p q : P} (h : cl F x y z p q) : cl F x y z (s p) (s q) := by
  induction h with
  | rel p q h =>
    obtain ⟨i, h1, h2, h3⟩ := h
    refine .rel _ _ ⟨e i, (tied_sym hx hy hz i).2 h1, ?_, ?_⟩
    · rw [hx, hy, hz]; simpa only [s.injective.eq_iff] using h2
    · rw [hx, hy, hz]; simpa only [s.injective.eq_iff] using h3
  | refl p => exact .refl _
  | symm p q _ ih => exact .symm _ _ ih
  | trans p q r _ _ h1 h2 => exact .trans _ _ _ h1 h2

/-- The classes of points. -/
abbrev Cl (F : Type v) [Field F] (x y z : ι → P) : Type u := Quotient (cl F x y z)

variable (F x y z) in
/-- The class of a point. -/
abbrev cm (p : P) : Cl F x y z := Quotient.mk (cl F x y z) p

open Classical in
/-- Keep the values of `f` on the classes in `D` and replace the others by zero. -/
noncomputable def cut (D : Set (Cl F x y z)) : (P → F) →ₗ[F] (P → F) where
  toFun f := fun p => if cm F x y z p ∈ D then f p else 0
  map_add' f g := by funext p; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by
    funext p; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

omit [Fintype P] in
open Classical in
lemma cut_apply (D : Set (Cl F x y z)) (f : P → F) (p : P) :
    cut D f p = if cm F x y z p ∈ D then f p else 0 := rfl

omit [Fintype P] in
lemma K1_cut (D : Set (Cl F x y z)) {m : Dual F (P → F)} (hm : m ∈ K1 F x y z) :
    m.comp (cut D) ∈ K1 F x y z := by
  have : K1 F x y z ≤ (K1 F x y z).comap (LinearMap.dualMap (cut D)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨hK, i, p, q, rfl⟩
    by_cases h0 : p = 0 ∧ q = 0
    · simp [h0.1, h0.2]
    obtain ⟨h1, h2⟩ := cl_tied (i := i) ⟨p, q, h0, hK⟩
    have h1 : cm F x y z (y i) = cm F x y z (x i) := (Quotient.sound h1).symm
    have h2 : cm F x y z (z i) = cm F x y z (x i) := (Quotient.sound h2).symm
    rw [SetLike.mem_coe, Submodule.mem_comap]
    by_cases hD : cm F x y z (x i) ∈ D
    · refine Submodule.subset_span ⟨?_, i, p, q, ?_⟩
      · convert hK using 1
        ext f; simp [cut_apply, h1, h2, hD]
      · ext f; simp [cut_apply, h1, h2, hD]
    · convert Submodule.zero_mem _ using 1
      ext f; simp [cut_apply, h1, h2, hD]
  exact this hm

/-- The classes touched by some triples. -/
noncomputable def cls [DecidableEq (Cl F x y z)] (T : Finset ι) : Finset (Cl F x y z) :=
  T.biUnion fun i => {cm F x y z (x i), cm F x y z (y i), cm F x y z (z i)}

omit [Fintype P] in
lemma mem_cls [DecidableEq (Cl F x y z)] {T : Finset ι} {d : Cl F x y z} :
    d ∈ cls T ↔ ∃ i ∈ T, d = cm F x y z (x i) ∨ d = cm F x y z (y i) ∨ d = cm F x y z (z i) := by
  simp [cls]

omit [Fintype P] in
lemma span_cut [DecidableEq (Cl F x y z)] {T : Finset ι} {D : Set (Cl F x y z)}
    (hD : ∀ d ∈ cls T, d ∉ D) {m : Dual F (P → F)}
    (hm : m ∈ pairSpan F (dl (F := F) x y) (dl x z) T) : m.comp (cut D) = 0 := by
  have : pairSpan F (dl (F := F) x y) (dl x z) T ≤ LinearMap.ker (LinearMap.dualMap (cut D)) := by
    refine pairSpan_le fun i hi => ?_
    have h1 := hD _ (mem_cls.2 ⟨i, hi, Or.inl rfl⟩)
    have h2 := hD _ (mem_cls.2 ⟨i, hi, Or.inr (Or.inl rfl)⟩)
    have h3 := hD _ (mem_cls.2 ⟨i, hi, Or.inr (Or.inr rfl)⟩)
    constructor <;> rw [LinearMap.mem_ker] <;> ext f <;> simp [cut_apply, h1, h2, h3]
  exact this hm

/-- Triples without relations have rank at least two thirds of the number of classes they touch. -/
lemma rank_cls [DecidableEq ι] [DecidableEq (Cl F x y z)] (T : Finset ι)
    (hT : ∀ i ∈ T, ¬ Tied F x y z i) :
    2 * (cls (F := F) (x := x) (y := y) (z := z) T).card + 3 * finrank F (K1 F x y z) ≤
      3 * finrank F ↥(K1 F x y z ⊔ pairSpan F (dl (F := F) x y) (dl x z) T) := by
  induction T using Finset.induction_on with
  | empty =>
    have := Submodule.finrank_mono (le_sup_left : K1 F x y z ≤
      K1 F x y z ⊔ pairSpan F (dl (F := F) x y) (dl x z) ((∅ : Finset ι) : Set ι))
    simp only [cls, Finset.biUnion_empty, Finset.card_empty]
    omega
  | insert e T he ih =>
    have ih := ih fun i hi => hT i (Finset.mem_insert_of_mem hi)
    have hte := hT e (Finset.mem_insert_self _ _)
    set V := K1 F x y z ⊔ pairSpan F (dl (F := F) x y) (dl x z) (T : Set ι) with hVdef
    set V' := K1 F x y z ⊔ pairSpan F (dl (F := F) x y) (dl x z) ((insert e T : Finset ι) : Set ι)
      with hV'def
    have hVV : V ≤ V' := sup_le_sup_left (pairSpan_mono _ _ (by simp)) _
    have ha : dl x y e ∈ V' := Submodule.mem_sup_right (left_mem _ _ (by simp))
    have hb : dl x z e ∈ V' := Submodule.mem_sup_right (right_mem _ _ (by simp))
    set N := cls (F := F) (x := x) (y := y) (z := z) T with hN
    set E : Finset (Cl F x y z) := {cm F x y z (x e), cm F x y z (y e), cm F x y z (z e)} with hE
    have hins : cls (insert e T) = E ∪ N := by rw [cls, Finset.biUnion_insert]; rfl
    have hc3 : E.card ≤ 3 := Finset.card_le_three
    have hcu := Finset.card_union_le E N
    -- elements of `V` cut to new classes lie in `K1`
    have hcut : ∀ D : Set (Cl F x y z), (∀ d ∈ N, d ∉ D) → ∀ m ∈ V, m.comp (cut D) ∈ K1 F x y z := by
      intro D hD m hm
      obtain ⟨k, hk, s, hs, rfl⟩ := Submodule.mem_sup.1 hm
      rw [LinearMap.add_comp, span_cut hD hs, add_zero]
      exact K1_cut D hk
    -- and vanish on the indicator of a new class
    have hind : ∀ d, d ∉ N → ∀ m ∈ V, m (cut {d} fun _ => 1) = 0 := by
      intro d hd m hm
      have h1 := hcut {d} (fun d' hd' h => hd (by rw [← Set.mem_singleton_iff.1 h]; exact hd')) m hm
      have h2 : ∀ m ∈ K1 F x y z, m (fun _ => 1) = 0 := by
        intro m hm
        have : K1 F x y z ≤ LinearMap.ker (LinearMap.applyₗ (R := F) (fun _ : P => (1 : F))) :=
          Submodule.span_le.2 (by rintro _ ⟨-, i, p, q, rfl⟩; simp)
        exact this hm
      exact h2 _ h1
    by_cases hcomb : ∀ p q : F, p • dl x y e + q • dl x z e ∈ V → p = 0 ∧ q = 0
    · have := add_two hVV ha hb hcomb
      rw [hins]; omega
    push Not at hcomb
    obtain ⟨p, q, hV, hpq⟩ := hcomb
    have hpq' : ¬ (p = 0 ∧ q = 0) := fun h => hpq h.1 h.2
    -- some class of `e` is old
    have hold : ∃ d ∈ E, d ∈ N := by
      by_contra hcon
      push Not at hcon
      have h1 := hcut (E : Set (Cl F x y z)) (fun d hd h => hcon d h hd) _ hV
      refine hte ⟨p, q, hpq', K1_le ?_⟩
      convert h1 using 1
      ext f; simp [cut_apply, hE]
    have hnew1 : (E \ N).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro d hd d' hd'
      by_contra hne
      rw [Finset.mem_sdiff] at hd hd'
      have e1 := hind d hd.2 _ hV
      have e2 := hind d' hd'.2 _ hV
      obtain ⟨o, ho, hoN⟩ := hold
      have n1 : o ≠ d := fun h => hd.2 (h ▸ hoN)
      have n2 : o ≠ d' := fun h => hd'.2 (h ▸ hoN)
      apply hpq'
      simp only [hE, Finset.mem_insert, Finset.mem_singleton] at hd hd' ho
      simp only [LinearMap.add_apply, LinearMap.smul_apply, dl_apply, cut_apply,
        Set.mem_singleton_iff, smul_eq_mul] at e1 e2
      obtain ⟨hd, -⟩ := hd
      obtain ⟨hd', -⟩ := hd'
      rcases ho with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
        rcases hd' with rfl | rfl | rfl <;>
        first
          | exact absurd rfl n1
          | exact absurd rfl n2
          | exact absurd rfl hne
          | (simp only [n1, n2, hne, Ne.symm hne, ite_true, ite_false,
              sub_zero, zero_sub, mul_one, mul_zero, add_zero, zero_add, mul_neg,
              sub_self] at e1 e2
             first
              | exact ⟨e1, e2⟩
              | exact ⟨e2, e1⟩
              | exact ⟨by linear_combination -e1 - e2, by linear_combination e2⟩
              | exact ⟨by linear_combination -e1 - e2, by linear_combination e1⟩
              | exact ⟨by linear_combination e1, by linear_combination -e1 - e2⟩
              | exact ⟨by linear_combination e2, by linear_combination -e1 - e2⟩)
    have hU : (E ∪ N).card = N.card + (E \ N).card := by
      rw [Finset.union_comm, ← Finset.union_sdiff_self_eq_union,
        Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    rw [hins, hU]
    by_cases h0 : (E \ N).card = 0
    · have := Submodule.finrank_mono hVV; omega
    · obtain ⟨d, hd⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      rw [Finset.mem_sdiff] at hd
      have hlt : V < V' := by
        refine lt_of_le_of_ne hVV fun h => ?_
        have e1 := hind d hd.2 _ (h ▸ ha)
        have e2 := hind d hd.2 _ (h ▸ hb)
        obtain ⟨o, ho, hoN⟩ := hold
        have n1 : o ≠ d := fun h => hd.2 (h ▸ hoN)
        simp only [hE, Finset.mem_insert, Finset.mem_singleton] at hd ho
        simp only [dl_apply, cut_apply, Set.mem_singleton_iff] at e1 e2
        obtain ⟨hd, -⟩ := hd
        have key : ∀ A B : Prop, [Decidable A] → [Decidable B] →
            (if A then (1 : F) else 0) - (if B then 1 else 0) = 0 → (A ↔ B) := by
          intro A B _ _ h
          by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB] at h ⊢
        have k1 := key _ _ e1
        have k2 := key _ _ e2
        have a1 : cm F x y z (x e) = d := by
          rcases hd with h | h | h
          exacts [h.symm, k1.1 h.symm, k2.1 h.symm]
        rcases ho with h | h | h
        exacts [n1 (h.trans a1), n1 (h.trans (k1.2 a1)), n1 (h.trans (k2.2 a1))]
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega

variable [Infinite F] [DecidableEq ι]
include H

/-- The relations on single triples use up almost half of the dimension. -/
lemma dim_K1 [Fintype (Cl F x y z)] (hfree : ∀ i, ¬ Dead F x y z i) :
    Fintype.card P ≤ 2 * finrank F (K1 F x y z) + Fintype.card (Cl F x y z) := by
  classical
  let Z := (K1 F x y z).dualCoannihilator
  have hrel : ∀ i, Tied F x y z i → ∀ f ∈ Z, (f (x i) = 0 → f (y i) = 0 → f (z i) = 0) ∧
      (f (x i) = 0 → f (z i) = 0 → f (y i) = 0) ∧ (f (y i) = 0 → f (z i) = 0 → f (x i) = 0) := by
    rintro i ⟨p, q, hpq, hK⟩ f hf
    obtain ⟨n1, n2, n3⟩ := H.not_mem (hfree i)
    have h1 := (Submodule.mem_dualCoannihilator _).1 hf _
      (Submodule.subset_span ⟨hK, i, p, q, rfl⟩)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, dl_apply, smul_eq_mul] at h1
    have hp : p ≠ 0 := by
      rintro rfl
      have hq : q ≠ 0 := fun h => hpq ⟨rfl, h⟩
      rw [zero_smul, zero_add] at hK
      exact n2 ((Submodule.smul_mem_iff _ hq).1 hK)
    have hq : q ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at hK
      exact n1 ((Submodule.smul_mem_iff _ hp).1 hK)
    have hs : p + q ≠ 0 := by
      intro h
      have hq' : q = -p := by linear_combination h
      refine n3 ((Submodule.smul_mem_iff _ hq).1 ?_)
      convert hK using 1
      ext g; simp [hq']; ring
    refine ⟨fun h2 h3 => ?_, fun h2 h3 => ?_, fun h2 h3 => ?_⟩
    · rw [h2, h3] at h1; simpa [hq] using h1
    · rw [h2, h3] at h1; simpa [hp] using h1
    · rw [h2, h3] at h1
      exact (mul_eq_zero.1 (by linear_combination -h1 : (p + q) * f (x i) = 0)).resolve_left hs
  have h := greedy (F := F) (cm F x y z) Z (fun a b c => ∃ i, Tied F x y z i ∧
      ((a = x i ∧ b = y i ∧ c = z i) ∨ (a = y i ∧ b = x i ∧ c = z i) ∨
        (a = z i ∧ b = x i ∧ c = y i)))
    (by
      rintro a b c ⟨i, hi, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
      exacts [H.yz i, H.xz i, H.xy i])
    (by
      rintro a b c ⟨i, hi, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ f hf ha hb
      exacts [(hrel i hi f hf).1 ha hb, (hrel i hi f hf).1 hb ha, (hrel i hi f hf).2.1 hb ha])
    (by
      rintro a b c ⟨i, hi, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ f hf ha hb
      exacts [(hrel i hi f hf).2.1 ha hb, (hrel i hi f hf).2.2 ha hb, (hrel i hi f hf).2.2 hb ha])
    (by
      intro B hB
      have key : ∀ p q, cl F x y z p q → (p ∈ B ↔ q ∈ B) := by
        intro p q h
        induction h with
        | rel p q h =>
          obtain ⟨i, hi, h1, h2⟩ := h
          have c1 := hB _ _ _ ⟨i, hi, Or.inl ⟨rfl, rfl, rfl⟩⟩
          have c2 := hB _ _ _ ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
          have c3 := hB _ _ _ ⟨i, hi, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> tauto
        | refl p => rfl
        | symm p q _ ih => exact ih.symm
        | trans p q r _ _ h1 h2 => exact h1.trans h2
      exact fun p q h hp => (key p q (Quotient.exact h)).1 hp)
  have h2 := dim_add (K1 F x y z)
  change finrank F Z + _ = _ at h2
  omega

end TSys
end NormalLift
