import NormalLift.Count

/-! **The tree theorem.** A connected family of triples on an odd number of points, with symmetries
that are transitive on the points, contains a spanning tree. -/

open Module Parity PathTheorem

namespace NormalLift

universe u
variable {ι P : Type u}

/-- `S` is a spanning tree of triples: it connects all points and has `(|P| - 1) / 2` triples. -/
def IsTree [Fintype P] (x y z : ι → P) (S : Finset ι) : Prop :=
  2 * S.card + 1 = Fintype.card P ∧
    ∀ R : Setoid P, (∀ i ∈ S, R (x i) (y i) ∧ R (x i) (z i)) → ∀ p q, R p q

variable [Fintype P] {x y z : ι → P}

/-- Functions that are constant on triples that connect the points are constant. -/
lemma finrank_zeros_le {S : Finset ι}
    (h : ∀ R : Setoid P, (∀ i ∈ S, R (x i) (y i) ∧ R (x i) (z i)) → ∀ p q, R p q) :
    finrank ℚ (pairSpan ℚ (dl (F := ℚ) x y) (dl x z) S).dualCoannihilator ≤ 1 := by
  by_cases hP : Nonempty P
  swap
  · have : IsEmpty P := not_nonempty_iff.1 hP
    refine (Submodule.finrank_le _).trans ?_
    simp
  refine finrank_le_one ⟨fun _ => 1, ?_⟩ fun f => ?_
  · rw [Submodule.mem_dualCoannihilator]
    intro m hm
    have : pairSpan ℚ (dl (F := ℚ) x y) (dl x z) S ≤
        LinearMap.ker (LinearMap.applyₗ (R := ℚ) (fun _ : P => (1 : ℚ))) :=
      pairSpan_le fun i _ => by constructor <;> simp
    exact this hm
  · refine ⟨f.1 (Classical.arbitrary P), Subtype.ext (funext fun q => ?_)⟩
    have h1 := (Submodule.mem_dualCoannihilator _).1 f.2
    have : f.1 (Classical.arbitrary P) = f.1 q := h (Setoid.ker f.1) (fun i hi =>
      ⟨(sub_eq_zero.1 (h1 _ (left_mem _ _ (Finset.mem_coe.2 hi)))).symm,
        (sub_eq_zero.1 (h1 _ (right_mem _ _ (Finset.mem_coe.2 hi)))).symm⟩) _ q
    simp [this]

/-- Fewer than `(|P| - 1) / 2` triples do not connect the points. -/
lemma le_of_spans {S : Finset ι}
    (h : ∀ R : Setoid P, (∀ i ∈ S, R (x i) (y i) ∧ R (x i) (z i)) → ∀ p q, R p q) :
    Fintype.card P ≤ 2 * S.card + 1 := by
  classical
  have h1 := dim_add (pairSpan ℚ (dl (F := ℚ) x y) (dl x z) S)
  have h2 := finrank_pairSpan_le (F := ℚ) (dl (F := ℚ) x y) (dl x z) S
  have h3 := finrank_zeros_le h
  omega

/-- A small smallest kernel gives a tree. -/
lemma tree_of_ker [Fintype ι] [DecidableEq ι] (hodd : Odd (Fintype.card P)) {t : ι → ℚ}
    (hk : finrank ℚ (LinearMap.ker (form (dl (F := ℚ) x y) (dl x z) t)) ≤ 1) :
    ∃ S, IsTree x y z S := by
  classical
  obtain ⟨o⟩ : Nonempty P := Fintype.card_pos_iff.1 hodd.pos
  obtain ⟨S, t', h1, h2, h3⟩ := exists_matching _ (P → ℚ) (dl (F := ℚ) x y) (dl x z) rfl
  have h4 := h3 t
  rw [finrank_fintype_fun_eq_card] at h2
  have h5 := dim_add (pairSpan ℚ (dl (F := ℚ) x y) (dl x z) S)
  have h6 : finrank ℚ (pairSpan ℚ (dl (F := ℚ) x y) (dl x z) S).dualCoannihilator ≤ 1 := by omega
  have hmem : ∀ f : P → ℚ, (∀ i ∈ S, f (x i) = f (y i) ∧ f (x i) = f (z i)) →
      f ∈ (pairSpan ℚ (dl (F := ℚ) x y) (dl x z) S).dualCoannihilator := by
    intro f hf
    rw [Submodule.mem_dualCoannihilator]
    intro m hm
    have : pairSpan ℚ (dl (F := ℚ) x y) (dl x z) S ≤
        LinearMap.ker (LinearMap.applyₗ (R := ℚ) f) :=
      pairSpan_le fun i hi => by simp [(hf i hi).1.symm, (hf i hi).2.symm]
    exact this hm
  have hspan : ∀ R : Setoid P, (∀ i ∈ S, R (x i) (y i) ∧ R (x i) (z i)) → ∀ p q, R p q := by
    intro R hR p q
    by_contra hpq
    let f : P → ℚ := fun r => if R p r then 1 else 0
    have hf : ∀ a b, R a b → f a = f b := fun a b h => by
      simp only [f]; congr 1
      exact propext ⟨fun h' => R.trans h' h, fun h' => R.trans h' (R.symm h)⟩
    have m1 := hmem f fun i hi => ⟨hf _ _ (hR i hi).1, hf _ _ (hR i hi).2⟩
    have m2 := hmem (fun _ => 1) fun i hi => ⟨rfl, rfl⟩
    obtain ⟨⟨v, hv⟩, h⟩ := finrank_le_one_iff.1 h6
    obtain ⟨a, ha⟩ := h ⟨f, m1⟩
    obtain ⟨b, hb⟩ := h ⟨_, m2⟩
    have ha : ∀ r, a * v r = f r := fun r => congrFun (congrArg Subtype.val ha) r
    have hb : ∀ r, b * v r = 1 := fun r => congrFun (congrArg Subtype.val hb) r
    have hp := ha p
    have hq := ha q
    simp only [f, R.refl p, hpq, ite_true, ite_false] at hp hq
    rcases mul_eq_zero.1 hq with h0 | h0
    · rw [h0, zero_mul] at hp; exact zero_ne_one hp
    · have := hb q; rw [h0, mul_zero] at this; exact zero_ne_one this
  refine ⟨S, ?_, hspan⟩
  have h7 := le_of_spans hspan
  obtain ⟨m, hm⟩ := hodd
  have h8 : 1 ≤ finrank ℚ (pairSpan ℚ (dl (F := ℚ) x y) (dl x z) S).dualCoannihilator := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
    intro h
    have m2 := hmem (fun _ => 1) fun i hi => ⟨rfl, rfl⟩
    rw [h, Submodule.mem_bot] at m2
    exact one_ne_zero (congrFun m2 o)
  omega

variable (x y z) in
/-- Points joined by dead triples. -/
def dead [Fintype ι] : Setoid P := Relation.EqvGen.setoid fun p q => ∃ i, TSys.Dead ℚ x y z i ∧
  (p = x i ∨ p = y i ∨ p = z i) ∧ (q = x i ∨ q = y i ∨ q = z i)

omit [Fintype P] in
lemma dead_core [Fintype ι] {p q : P} (h : dead x y z p q) : df ℚ p q ∈ TSys.K ℚ x y z := by
  have hs : ∀ {p q}, df ℚ p q ∈ TSys.K ℚ x y z → df ℚ q p ∈ TSys.K ℚ x y z := fun {p q} h => by
    convert Submodule.neg_mem _ h using 1; ext f; simp
  have ht : ∀ {p q r}, df ℚ p q ∈ TSys.K ℚ x y z → df ℚ q r ∈ TSys.K ℚ x y z →
      df ℚ p r ∈ TSys.K ℚ x y z := fun {p q r} h h' => by
    convert Submodule.add_mem _ h h' using 1; ext f; simp
  have h0 : ∀ p, df ℚ p p ∈ TSys.K ℚ x y z := fun p => by
    convert Submodule.zero_mem _ using 1; ext f; simp
  induction h with
  | rel p q h =>
    obtain ⟨i, ⟨h1, h2⟩, h3, h4⟩ := h
    have h1 : df ℚ (x i) (y i) ∈ TSys.K ℚ x y z := h1
    have h2 : df ℚ (x i) (z i) ∈ TSys.K ℚ x y z := h2
    have key : ∀ r, (r = x i ∨ r = y i ∨ r = z i) → df ℚ (x i) r ∈ TSys.K ℚ x y z := by
      rintro r (rfl | rfl | rfl)
      exacts [h0 _, h1, h2]
    exact ht (hs (key p h3)) (key q h4)
  | refl p => exact h0 p
  | symm p q _ ih => exact hs ih
  | trans p q r _ _ h1 h2 => exact ht h1 h2

lemma dead_symm [Fintype ι] {e : ι ≃ ι} {s : P ≃ P} (hx : ∀ i, x (e i) = s (x i))
    (hy : ∀ i, y (e i) = s (y i)) (hz : ∀ i, z (e i) = s (z i)) {p q : P} (h : dead x y z p q) :
    dead x y z (s p) (s q) := by
  induction h with
  | rel p q h =>
    obtain ⟨i, h1, h2, h3⟩ := h
    refine .rel _ _ ⟨e i, (TSys.dead_sym hx hy hz i).2 h1, ?_, ?_⟩
    · rw [hx, hy, hz]; simpa only [s.injective.eq_iff] using h2
    · rw [hx, hy, hz]; simpa only [s.injective.eq_iff] using h3
  | refl p => exact .refl _
  | symm p q _ ih => exact .symm _ _ ih
  | trans p q r _ _ h1 h2 => exact .trans _ _ _ h1 h2

omit [Fintype P] in
lemma dead_triple [Fintype ι] {i : ι} (h : TSys.Dead ℚ x y z i) :
    dead x y z (x i) (y i) ∧ dead x y z (x i) (z i) :=
  ⟨.rel _ _ ⟨i, h, by simp, by simp⟩, .rel _ _ ⟨i, h, by simp, by simp⟩⟩

/-- The triples that are not dead, on the classes of the dead ones. -/
lemma TSys.quotient [Fintype ι] [DecidableEq ι] (H : TSys x y z) :
    TSys (fun i : {i // ¬ TSys.Dead ℚ x y z i} => Quotient.mk (dead x y z) (x i))
      (fun i => Quotient.mk _ (y i)) (fun i => Quotient.mk _ (z i)) where
  xy i h := (H.not_mem i.2).1 (dead_core (Quotient.exact h))
  xz i h := (H.not_mem i.2).2.1 (dead_core (Quotient.exact h))
  yz i h := (H.not_mem i.2).2.2 (dead_core (Quotient.exact h))
  trans q q' := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    obtain ⟨p', rfl⟩ := Quotient.exists_rep q'
    obtain ⟨e, s, hx, hy, hz, rfl⟩ := H.trans p p'
    have hs : ∀ a b, dead x y z a b ↔ dead x y z (s a) (s b) := by
      refine fun a b => ⟨dead_symm hx hy hz, fun h => ?_⟩
      have := dead_symm (x := x) (y := y) (z := z) (e := e.symm) (s := s.symm)
        (fun i => by rw [Equiv.eq_symm_apply, ← hx, Equiv.apply_symm_apply])
        (fun i => by rw [Equiv.eq_symm_apply, ← hy, Equiv.apply_symm_apply])
        (fun i => by rw [Equiv.eq_symm_apply, ← hz, Equiv.apply_symm_apply]) h
      rwa [s.symm_apply_apply, s.symm_apply_apply] at this
    refine ⟨e.subtypeEquiv fun i => not_congr (TSys.dead_sym hx hy hz i).symm,
      Quotient.congr s hs, fun i => ?_, fun i => ?_, fun i => ?_, rfl⟩
    · exact congrArg _ (hx i)
    · exact congrArg _ (hy i)
    · exact congrArg _ (hz i)
  conn R hR q q' := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    obtain ⟨p', rfl⟩ := Quotient.exists_rep q'
    refine H.conn (R.comap (Quotient.mk (dead x y z))) (fun i => ?_) p p'
    change R (Quotient.mk _ (x i)) (Quotient.mk _ (y i)) ∧ R (Quotient.mk _ (x i)) (Quotient.mk _ (z i))
    by_cases hi : TSys.Dead ℚ x y z i
    · obtain ⟨h1, h2⟩ := dead_triple hi
      have h1 : Quotient.mk (dead x y z) (x i) = Quotient.mk _ (y i) := Quotient.sound h1
      have h2 : Quotient.mk (dead x y z) (x i) = Quotient.mk _ (z i) := Quotient.sound h2
      rw [← h1, ← h2]
      exact ⟨R.refl _, R.refl _⟩
    · exact hR ⟨i, hi⟩

/-- The dead triples inside one of their classes. -/
lemma TSys.inside [Fintype ι] [DecidableEq ι] (H : TSys x y z) (d : Quotient (dead x y z)) :
    TSys (fun i : {i // TSys.Dead ℚ x y z i ∧ Quotient.mk (dead x y z) (x i) = d} =>
        (⟨x i, i.2.2⟩ : {p // Quotient.mk (dead x y z) p = d}))
      (fun i => ⟨y i, (Quotient.sound (dead_triple i.2.1).1).symm.trans i.2.2⟩)
      (fun i => ⟨z i, (Quotient.sound (dead_triple i.2.1).2).symm.trans i.2.2⟩) where
  xy i h := H.xy i (congrArg Subtype.val h)
  xz i h := H.xz i (congrArg Subtype.val h)
  yz i h := H.yz i (congrArg Subtype.val h)
  trans := by
    rintro ⟨p, hp⟩ ⟨p', hp'⟩
    obtain ⟨e, s, hx, hy, hz, rfl⟩ := H.trans p p'
    have hs : ∀ a b, dead x y z a b ↔ dead x y z (s a) (s b) := by
      refine fun a b => ⟨dead_symm hx hy hz, fun h => ?_⟩
      have := dead_symm (x := x) (y := y) (z := z) (e := e.symm) (s := s.symm)
        (fun i => by rw [Equiv.eq_symm_apply, ← hx, Equiv.apply_symm_apply])
        (fun i => by rw [Equiv.eq_symm_apply, ← hy, Equiv.apply_symm_apply])
        (fun i => by rw [Equiv.eq_symm_apply, ← hz, Equiv.apply_symm_apply]) h
      rwa [s.symm_apply_apply, s.symm_apply_apply] at this
    have hd : ∀ a, Quotient.mk (dead x y z) a = d ↔ Quotient.mk (dead x y z) (s a) = d := by
      intro a
      constructor
      · intro h
        exact (Quotient.sound ((hs a p).1 (Quotient.exact (h.trans hp.symm)))).trans hp'
      · intro h
        exact (Quotient.sound ((hs a p).2 (Quotient.exact (h.trans hp'.symm)))).trans hp
    exact ⟨e.subtypeEquiv fun i => by rw [TSys.dead_sym hx hy hz, hx, ← hd], s.subtypeEquiv hd,
      fun i => Subtype.ext (hx i), fun i => Subtype.ext (hy i), fun i => Subtype.ext (hz i), rfl⟩
  conn R hR := by
    have key : ∀ a b, dead x y z a b → ∀ ha hb, R ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b h
      induction h with
      | rel p q h =>
        obtain ⟨i, h1, h2, h3⟩ := h
        intro ha hb
        have hi : Quotient.mk (dead x y z) (x i) = d := by
          obtain ⟨h4, h5⟩ := dead_triple h1
          rcases h2 with rfl | rfl | rfl
          exacts [ha, (Quotient.sound h4).trans ha, (Quotient.sound h5).trans ha]
        obtain ⟨h4, h5⟩ := hR ⟨i, h1, hi⟩
        have h6 : ∀ r hr, (r = x i ∨ r = y i ∨ r = z i) → R ⟨x i, hi⟩ ⟨r, hr⟩ := by
          rintro r hr (rfl | rfl | rfl)
          exacts [R.refl _, h4, h5]
        exact R.trans (R.symm (h6 p ha h2)) (h6 q hb h3)
      | refl p => exact fun _ _ => R.refl _
      | symm p q _ ih => exact fun ha hb => R.symm (ih hb ha)
      | trans p q r h1 h2 ih1 ih2 =>
        intro ha hb
        have hq : Quotient.mk (dead x y z) q = d :=
          (Quotient.sound (Relation.EqvGen.symm _ _ h1) : Quotient.mk (dead x y z) q = _).trans ha
        exact R.trans (ih1 ha hq) (ih2 hq hb)
    exact fun a b => key a b (Quotient.exact (a.2.trans b.2.symm)) a.2 b.2

/-- **The tree theorem.** A connected family of triples on an odd number of points, whose symmetries
are transitive on the points, contains a spanning tree. -/
theorem TSys.exists_tree : ∀ (n : ℕ) {ι P : Type u} [Fintype ι] [Fintype P] {x y z : ι → P},
    TSys x y z → Fintype.card P = n → Odd n → ∃ S : Finset ι, IsTree x y z S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ι P _ _ x y z H hn hodd
    classical
    by_cases hfree : ∀ i, ¬ TSys.Dead ℚ x y z i
    · obtain ⟨t, -, ht⟩ := H.ker_of_free (F := ℚ) (hn ▸ hodd) hfree
      exact tree_of_ker (hn ▸ hodd) ht
    push Not at hfree
    obtain ⟨g, hg⟩ := hfree
    have : Fintype (Quotient (dead x y z)) := Fintype.ofFinite _
    obtain ⟨m, hm, hsize⟩ := class_size (dead x y z) fun p q => by
      obtain ⟨e, s, hx, hy, hz, h⟩ := H.trans p q
      exact ⟨s, fun a b => dead_symm hx hy hz, h⟩
    set c := Fintype.card (Quotient (dead x y z)) with hc
    have hcn : c < n := by
      rw [← hn]
      exact Fintype.card_lt_of_surjective_not_injective (Quotient.mk (dead x y z))
        Quotient.mk_surjective fun h => H.xy g (h (Quotient.sound (dead_triple hg).1))
    rw [hn] at hm
    have hcodd : Odd c := hodd.of_dvd_nat ⟨m, hm⟩
    have hmodd : Odd m := hodd.of_dvd_nat ⟨c, by rw [hm, mul_comm]⟩
    by_cases hc1 : c = 1
    · -- everything is dead
      obtain ⟨t, ht⟩ := exists_opt (dl (F := ℚ) x y) (dl x z)
      refine tree_of_ker (t := t) (hn ▸ hodd) ?_
      refine finrank_le_one ⟨fun _ => 1, TSys.const_ker t⟩ fun f => ?_
      refine ⟨f.1 (x g), Subtype.ext (funext fun q => ?_)⟩
      have h1 : Quotient.mk (dead x y z) (x g) = Quotient.mk _ q :=
        Fintype.card_le_one_iff.1 hc1.le _ _
      have h2 := sub_eq_zero.1 (dead_core (Quotient.exact h1) t ht f.1 f.2)
      simp only [LinearMap.proj_apply] at h2
      simp [h2]
    have hmn : m < n := by
      have := hcodd.pos
      have h2 : 2 ≤ c := by omega
      have := hmodd.pos
      nlinarith
    obtain ⟨S', hS1, hS2⟩ := ih c hcn H.quotient rfl hcodd
    have hin : ∀ d : Quotient (dead x y z), ∃ S : Finset {i // TSys.Dead ℚ x y z i ∧
        Quotient.mk (dead x y z) (x i) = d}, IsTree (P := {p // Quotient.mk (dead x y z) p = d})
        (fun i : {i // TSys.Dead ℚ x y z i ∧ Quotient.mk (dead x y z) (x i) = d} => ⟨x i, i.2.2⟩)
        (fun i => ⟨y i, (Quotient.sound (dead_triple i.2.1).1).symm.trans i.2.2⟩)
        (fun i => ⟨z i, (Quotient.sound (dead_triple i.2.1).2).symm.trans i.2.2⟩) S := fun d =>
      ih m hmn (H.inside d) (by rw [Fintype.card_subtype]; exact hsize d) hmodd
    choose Sd hSd1 hSd2 using hin
    let S : Finset ι := (Finset.univ.biUnion fun d => (Sd d).map (Function.Embedding.subtype _)) ∪
      S'.map (Function.Embedding.subtype _)
    have hmem1 : ∀ d, ∀ i ∈ Sd d, i.1 ∈ S := fun d i hi => Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨d, Finset.mem_univ _, Finset.mem_map.2 ⟨i, hi, rfl⟩⟩)
    have hmem2 : ∀ i ∈ S', i.1 ∈ S := fun i hi => Finset.mem_union_right _
      (Finset.mem_map.2 ⟨i, hi, rfl⟩)
    have hspan : ∀ R : Setoid P, (∀ i ∈ S, R (x i) (y i) ∧ R (x i) (z i)) → ∀ p q, R p q := by
      intro R hR
      have h1 : ∀ p q, dead x y z p q → R p q := by
        intro p q h
        exact hSd2 (Quotient.mk _ q) (R.comap Subtype.val) (fun i hi => hR i (hmem1 _ i hi))
          ⟨p, Quotient.sound h⟩ ⟨q, rfl⟩
      let R' : Setoid (Quotient (dead x y z)) :=
        { r := fun a b => ∀ p q, Quotient.mk _ p = a → Quotient.mk _ q = b → R p q
          iseqv := ⟨fun a p q hp hq => h1 p q (Quotient.exact (hp.trans hq.symm)),
            fun h p q hp hq => R.symm (h q p hq hp), fun {a b c} h h' p q hp hq => by
              obtain ⟨r, hr⟩ := Quotient.exists_rep b
              exact R.trans (h p r hp hr) (h' r q hr hq)⟩ }
      have h2 := hS2 R' fun i hi => by
        obtain ⟨h3, h4⟩ := hR i (hmem2 i hi)
        exact ⟨fun p q hp hq => R.trans (h1 _ _ (Quotient.exact hp))
            (R.trans h3 (R.symm (h1 _ _ (Quotient.exact hq)))),
          fun p q hp hq => R.trans (h1 _ _ (Quotient.exact hp))
            (R.trans h4 (R.symm (h1 _ _ (Quotient.exact hq))))⟩
      exact fun p q => h2 (Quotient.mk _ p) (Quotient.mk _ q) p q rfl rfl
    refine ⟨S, ?_, hspan⟩
    have h1 := le_of_spans hspan
    have h2 : S.card ≤ ∑ d, (Sd d).card + S'.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_map _).le)
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ => (Finset.card_map _).le)
    have h3 : ∀ d, 2 * (Sd d).card + 1 = m := fun d => by
      rw [hSd1 d, Fintype.card_subtype]; exact hsize d
    have h4 : 2 * ∑ d, (Sd d).card + c = n := by
      have : ∑ d : Quotient (dead x y z), (2 * (Sd d).card + 1) = c * m := by
        simp only [h3, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← hc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_univ, ← hc] at this
      omega
    rw [← hc] at hS1
    rw [hn] at h1 ⊢
    omega

/-- **The tree theorem, for group actions.** A group acts transitively on a finite set `P` with an odd
number of points, and `T` is an invariant set of triples of points that connects `P`. Then some
`(|P| - 1) / 2` triples of `T` already connect `P`. -/
theorem spanning_tree {Γ : Type*} [Group Γ] {P : Type u} [Fintype P] [DecidableEq P] [MulAction Γ P]
    [MulAction.IsPretransitive Γ P] (hodd : Odd (Fintype.card P)) (T : Finset (Finset P))
    (h3 : ∀ t ∈ T, t.card = 3) (hinv : ∀ γ : Γ, ∀ t ∈ T, t.image (γ • ·) ∈ T)
    (hconn : ∀ R : Setoid P, (∀ t ∈ T, ∀ p ∈ t, ∀ q ∈ t, R p q) → ∀ p q, R p q) :
    ∃ S ⊆ T, 2 * S.card + 1 = Fintype.card P ∧
      ∀ R : Setoid P, (∀ t ∈ S, ∀ p ∈ t, ∀ q ∈ t, R p q) → ∀ p q, R p q := by
  classical
  let D : P × P × P → Prop := fun i => i.1 ≠ i.2.1 ∧ i.1 ≠ i.2.2 ∧ i.2.1 ≠ i.2.2 ∧
    ({i.1, i.2.1, i.2.2} : Finset P) ∈ T
  let v : Subtype D → Finset P := fun i => {i.1.1, i.1.2.1, i.1.2.2}
  have hR : ∀ (R : Setoid P) (i : Subtype D), R i.1.1 i.1.2.1 ∧ R i.1.1 i.1.2.2 →
      ∀ p ∈ v i, ∀ q ∈ v i, R p q := by
    intro R i ⟨h1, h2⟩
    have key : ∀ p ∈ v i, R i.1.1 p := by
      intro p hp
      simp only [v, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [R.refl _, h1, h2]
    exact fun p hp q hq => R.trans (R.symm (key p hp)) (key q hq)
  have hD : ∀ γ : Γ, ∀ i : P × P × P, D i → D (γ • i.1, γ • i.2.1, γ • i.2.2) := by
    rintro γ i ⟨h1, h2, h4, h5⟩
    refine ⟨fun h => h1 (MulAction.injective γ h), fun h => h2 (MulAction.injective γ h),
      fun h => h4 (MulAction.injective γ h), ?_⟩
    simpa [Finset.image_insert] using hinv γ _ h5
  have hD' : ∀ γ : Γ, ∀ i : P × P × P, D i ↔ D (γ • i.1, γ • i.2.1, γ • i.2.2) := fun γ i =>
    ⟨hD γ i, fun h => by simpa using hD γ⁻¹ _ h⟩
  have H : TSys (fun i : Subtype D => i.1.1) (fun i => i.1.2.1) (fun i => i.1.2.2) := by
    refine ⟨fun i => i.2.1, fun i => i.2.2.1, fun i => i.2.2.2.1, fun p q => ?_, fun R h => ?_⟩
    · obtain ⟨γ, rfl⟩ := MulAction.exists_smul_eq Γ p q
      exact ⟨((MulAction.toPerm γ).prodCongr ((MulAction.toPerm γ).prodCongr
        (MulAction.toPerm γ))).subtypeEquiv (hD' γ), MulAction.toPerm γ, fun i => rfl, fun i => rfl,
        fun i => rfl, rfl⟩
    · refine hconn R fun t ht => ?_
      obtain ⟨p, q, r, h1, h2, h4, rfl⟩ := Finset.card_eq_three.1 (h3 t ht)
      exact hR R ⟨(p, q, r), h1, h2, h4, ht⟩ (h _)
  obtain ⟨S, hS1, hS2⟩ := H.exists_tree _ rfl hodd
  obtain ⟨S₀, hS₀, hinj, him⟩ : ∃ S₀ ⊆ S, Set.InjOn v S₀ ∧ S₀.image v = S.image v := by
    obtain ⟨S₀, h1, h2⟩ := (S : Set (Subtype D)).exists_subset_bijOn v
    refine ⟨(Set.toFinite S₀).toFinset, fun i hi => h1 (by simpa using hi), ?_, ?_⟩
    · simpa using h2.injOn
    · ext t
      have := congrArg (t ∈ ·) h2.image_eq
      simpa using this
  have hspan : ∀ R : Setoid P, (∀ t ∈ S.image v, ∀ p ∈ t, ∀ q ∈ t, R p q) → ∀ p q, R p q := by
    intro R h
    refine hS2 R fun i hi => ?_
    have := h _ (Finset.mem_image_of_mem _ hi)
    exact ⟨this _ (by simp [v]) _ (by simp [v]), this _ (by simp [v]) _ (by simp [v])⟩
  refine ⟨S.image v, fun t ht => ?_, ?_, hspan⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact i.2.2.2.2
  · have h1 := le_of_spans (x := fun i : Subtype D => i.1.1) (y := fun i => i.1.2.1)
      (z := fun i => i.1.2.2) (S := S₀) fun R h => hspan R fun t ht => by
        rw [← him] at ht
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
        exact hR R i (h i hi)
    have h2 : (S.image v).card = S₀.card := by
      rw [← him, Finset.card_image_of_injOn hinj]
    have h4 : (S.image v).card ≤ S.card := Finset.card_image_le
    omega

end NormalLift
