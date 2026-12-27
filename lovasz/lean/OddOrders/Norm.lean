import OddOrders.Chain

/-! A closed chain of hexagons with a wide turn that is as short as possible has no short chords.
(`ODD_ORDERS.md`). -/

namespace OddOrders

open HardCase PathTheorem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-! ### Lists -/

/-- A chain from `x` over `A` to `z`. -/
def Seg {α : Type*} (S : α → α → Prop) (x : α) (A : List α) (z : α) : Prop :=
  List.IsChain S (x :: (A ++ [z]))

section
variable {α : Type*} {S S' : α → α → Prop} {x x' z z' : α} {A B : List α}

@[simp] lemma seg_nil : Seg S x [] z ↔ S x z := by simp [Seg]

@[simp] lemma seg_cons {w : α} : Seg S x (w :: A) z ↔ S x w ∧ Seg S w A z := by simp [Seg]

lemma Seg.head (h : Seg S x A z) (hh : ∀ w, S x w → S x' w) : Seg S x' A z := by
  cases A with
  | nil => rw [seg_nil] at *; exact hh _ h
  | cons w A => rw [seg_cons] at *; exact ⟨hh _ h.1, h.2⟩

lemma Seg.tail (h : Seg S x A z) (ht : ∀ w, S w z → S' w z') (hm : ∀ u w, S u w → S' u w) :
    Seg S' x A z' := by
  induction A generalizing x with
  | nil => rw [seg_nil] at *; exact ht _ h
  | cons w A ih => rw [seg_cons] at *; exact ⟨hm _ _ h.1, ih h.2⟩

lemma chain_one : Cycle.Chain S ((x :: A : List α) : Cycle α) ↔ Seg S x A x := by
  rw [Cycle.chain_coe_cons]; rfl

lemma chain_two : Cycle.Chain S ((x :: (A ++ z :: B) : List α) : Cycle α) ↔
    Seg S x A z ∧ Seg S z B x := by
  rw [chain_one]
  induction A generalizing x with
  | nil => simp
  | cons w A ih =>
    have : ∀ y, Seg S w (A ++ z :: B) y ↔ Seg S w A z ∧ Seg S z B y := by
      intro y
      clear ih
      induction A generalizing w with
      | nil => simp
      | cons w' A ih => simp [ih, and_assoc]
    simp [this, and_assoc]

lemma exists_rot {l : List α} (hx : x ∈ l) (hz : z ∈ l) (h : x ≠ z) :
    ∃ A B, l ~r x :: (A ++ z :: B) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  have h1 : (s ++ x :: t) ~r x :: (t ++ s) := by
    have := List.IsRotated.symm (List.isRotated_append (l := x :: t) (l' := s))
    simpa using this
  have h2 : z ∈ t ++ s := by
    have := h1.mem_iff.1 hz
    simpa [h.symm] using this
  obtain ⟨A, B, h3⟩ := List.append_of_mem h2
  exact ⟨A, B, by rwa [h3] at h1⟩

end

lemma Cyc.rot {l l' : List G} (h : Cyc a b D l) (hr : l ~r l') : Cyc a b D l' := by
  refine ⟨fun h0 => h.ne ?_, (hr.map _).nodup_iff.1 h.pts, (hr.map _).nodup_iff.1 h.hex, ?_⟩
  · subst h0; exact List.isRotated_nil_iff.1 hr
  · rw [← (Cycle.coe_eq_coe (α := G)).2 hr]; exact h.chain

/-- `C` splits into two cycles with at most four hexagons more, which are not both narrow. -/
def Splits (a b c : G) (D : Subgroup G) (l : List G) : Prop :=
  ∃ l₁ l₂, Cyc a b D l₁ ∧ Cyc a b D l₂ ∧ l₁.length + l₂.length ≤ l.length + 4 ∧
    ∀ T₁ T₂, Cycle.Chain (Nar a b c T₁) (l₁ : Cycle G) → Cycle.Chain (Nar a b c T₂) (l₂ : Cycle G) →
      Cycle.Chain (Nar a b c (T₁ + T₂)) (l : Cycle G)

section
variable (H : Pts a b c D)
include H

omit H in
lemma Nar.mono {T T' : ℕ} (hT : T ≤ T') (x y : G) (h : Nar a b c T x y) : Nar a b c T' x y :=
  Near.mono h hT

lemma nar_a {T : ℕ} {q y : G} : Nar a b c T (q * a) y ↔ Near b c T (q⁻¹ * y) := by
  unfold Nar; rw [H.aa]

variable {y y' : G} {A B : List G}

/-- Two points of the cycle are the points of a hexagon off the cycle. -/
lemma split_pp1 (h : Cyc a b D (y :: (A ++ y' :: B))) {q : G} (h1 : (q : G ⧸ D) = y)
    (h2 : ((q * a : G) : G ⧸ D) = y')
    (h3 : hx a b q ∉ (y :: (A ++ y' :: B)).map (hx a b)) : Splits a b c D (y :: (A ++ y' :: B)) := by
  obtain ⟨-, hp, hh, hc⟩ := h
  rw [chain_two] at hc
  refine ⟨y :: (A ++ q * a :: []), q :: ([] ++ y' :: B), ⟨by simp, ?_, ?_, ?_⟩, ⟨by simp, ?_, ?_, ?_⟩,
    by simp; omega, ?_⟩
  · simp [pt, List.nodup_append, h2] at hp ⊢; grind
  · simp [List.nodup_append, hx_a H] at hh h3 ⊢; grind
  · rw [chain_two, seg_nil]
    exact ⟨hc.1.tail (fun w hw => Eq.trans hw h2.symm) fun _ _ h => h, by
      unfold Adj; rw [H.aa, h1]⟩
  · simp [pt, List.nodup_append, h1] at hp ⊢; grind
  · simp [List.nodup_append] at hh h3 ⊢; grind
  · rw [chain_two, seg_nil]
    exact ⟨h2, hc.2.tail (fun w hw => Eq.trans hw h1.symm) fun _ _ h => h⟩
  · intro T₁ T₂ e1 e2
    rw [chain_two, seg_nil] at e1 e2
    rw [chain_two]
    rw [nar_a H] at e1
    refine ⟨e1.1.tail (fun w hw => hw.trans H e2.1) (Nar.mono (by omega)),
      e2.2.tail (fun w hw => ?_) (Nar.mono (by omega))⟩
    rw [add_comm]; exact hw.trans H e1.2

/-- Two points of the cycle have a common neighbour off the cycle. -/
lemma split_pp2 (h : Cyc a b D (y :: (A ++ y' :: B))) {q r : G} (h1 : (q : G ⧸ D) = y)
    (h2 : ((q * a : G) : G ⧸ D) = r) (h2' : ((r * a : G) : G ⧸ D) = y')
    (h0 : (r : G ⧸ D) ∉ (y :: (A ++ y' :: B)).map (pt D))
    (h3 : hx a b q ∉ (y :: (A ++ y' :: B)).map (hx a b))
    (h4 : hx a b r ∉ (y :: (A ++ y' :: B)).map (hx a b)) (h5 : hx a b q ≠ hx a b r) :
    Splits a b c D (y :: (A ++ y' :: B)) := by
  obtain ⟨-, hp, hh, hc⟩ := h
  rw [chain_two] at hc
  refine ⟨y :: (A ++ r * a :: [q * a]), q :: ([r] ++ y' :: B), ⟨by simp, ?_, ?_, ?_⟩,
    ⟨by simp, ?_, ?_, ?_⟩, by simp; omega, ?_⟩
  · simp [pt, List.nodup_append, h2, h2'] at hp h0 ⊢; grind
  · simp [List.nodup_append, hx_a H] at hh h3 h4 ⊢; grind
  · rw [chain_two, seg_cons, seg_nil]
    exact ⟨hc.1.tail (fun w hw => Eq.trans hw h2'.symm) fun _ _ h => h, by
      unfold Adj; rw [H.aa, h2], by unfold Adj; rw [H.aa, h1]⟩
  · simp [pt, List.nodup_append, h1] at hp h0 ⊢; grind
  · simp [List.nodup_append] at hh h3 h4 ⊢; grind
  · rw [chain_two, seg_cons, seg_nil]
    exact ⟨⟨h2, h2'⟩, hc.2.tail (fun w hw => Eq.trans hw h1.symm) fun _ _ h => h⟩
  · intro T₁ T₂ e1 e2
    rw [chain_two, seg_cons, seg_nil] at e1 e2
    rw [chain_two]
    rw [nar_a H, nar_a H] at e1
    refine ⟨e1.1.tail (fun w hw => hw.trans H e2.1.2) (Nar.mono (by omega)),
      e2.2.tail (fun w hw => ?_) (Nar.mono (by omega))⟩
    rw [add_comm]; exact hw.trans H e1.2.2

/-- The third point of a hexagon of the cycle is on the cycle. -/
lemma split_pu0 (h : Cyc a b D (y :: (A ++ y' :: B))) (h1 : ((y' * b * a : G) : G ⧸ D) = y) :
    Splits a b c D (y :: (A ++ y' :: B)) := by
  obtain ⟨-, hp, hh, hc⟩ := h
  rw [chain_two] at hc
  refine ⟨y :: (A ++ y' * b :: []), y' * b * a * b :: B, ⟨by simp, ?_, ?_, ?_⟩,
    ⟨by simp, ?_, ?_, ?_⟩, by simp; omega, ?_⟩
  · simp [pt, List.nodup_append, H.pb] at hp ⊢; grind
  · simp [List.nodup_append, hx_b H] at hh ⊢; grind
  · rw [chain_two, seg_nil]
    exact ⟨hc.1.tail (fun w hw => (adj_b H).2 hw) fun _ _ h => h, h1⟩
  · simp [pt, List.nodup_append, H.pb, h1] at hp ⊢; grind
  · simp [List.nodup_append, hx_b H, hx_a H] at hh ⊢; grind
  · rw [chain_one]
    exact (hc.2.head fun w hw => (adj_third H).2 hw).tail (fun w hw => by
      rw [adj_b H]; exact Eq.trans hw h1.symm) fun _ _ h => h
  · intro T₁ T₂ e1 e2
    rw [chain_one] at e2
    rw [chain_two, seg_nil] at e1
    rw [chain_two]
    refine ⟨e1.1.tail (fun w hw => Nar.mono (by omega) _ _ ((nar_b H).1 hw)) (Nar.mono (by omega)),
      (e2.head fun w hw => (nar_third H).1 hw).tail (fun w hw => ?_) (Nar.mono (by omega))⟩
    rw [add_comm]; exact ((nar_b H).1 hw).trans H e1.2

/-- A hexagon off the cycle contains a point of the cycle and the third point of a hexagon of
the cycle. -/
lemma split_pu1 (h : Cyc a b D (y :: (A ++ y' :: B))) {q : G} (h1 : (q : G ⧸ D) = y)
    (h2 : ((q * a : G) : G ⧸ D) = (y' * b * a : G))
    (h0 : ((y' * b * a : G) : G ⧸ D) ∉ (y :: (A ++ y' :: B)).map (pt D))
    (h3 : hx a b q ∉ (y :: (A ++ y' :: B)).map (hx a b)) :
    Splits a b c D (y :: (A ++ y' :: B)) := by
  obtain ⟨-, hp, hh, hc⟩ := h
  rw [chain_two] at hc
  refine ⟨y :: (A ++ y' * b :: [q * a]), q :: ([] ++ y' * b * a * b :: B), ⟨by simp, ?_, ?_, ?_⟩,
    ⟨by simp, ?_, ?_, ?_⟩, by simp; omega, ?_⟩
  · simp [pt, List.nodup_append, H.pb, h2] at hp h0 ⊢; grind
  · simp [List.nodup_append, hx_b H, hx_a H] at hh h3 ⊢; grind
  · rw [chain_two, seg_cons, seg_nil]
    exact ⟨hc.1.tail (fun w hw => (adj_b H).2 hw) fun _ _ h => h, h2.symm, by
      unfold Adj; rw [H.aa, h1]⟩
  · simp [pt, List.nodup_append, H.pb, h1] at hp h0 ⊢; grind
  · simp [List.nodup_append, hx_b H, hx_a H] at hh h3 ⊢; grind
  · rw [chain_two, seg_nil, adj_b H]
    exact ⟨h2, (hc.2.head fun w hw => (adj_third H).2 hw).tail
      (fun w hw => Eq.trans hw h1.symm) fun _ _ h => h⟩
  · intro T₁ T₂ e1 e2
    rw [chain_two, seg_cons, seg_nil] at e1
    rw [chain_two] at e2 ⊢
    rw [nar_a H] at e1
    refine ⟨e1.1.tail (fun w hw => Nar.mono (by omega) _ _ ((nar_b H).1 hw)) (Nar.mono (by omega)),
      (e2.2.head fun w hw => (nar_third H).1 hw).tail (fun w hw => ?_) (Nar.mono (by omega))⟩
    rw [add_comm]; exact hw.trans H e1.2.2

/-- Two hexagons of the cycle have the same third point. -/
lemma split_uu0 (h : Cyc a b D (y :: (A ++ y' :: B)))
    (h1 : ((y * b * a : G) : G ⧸ D) = (y' * b * a : G))
    (h0 : ((y' * b * a : G) : G ⧸ D) ∉ (y :: (A ++ y' :: B)).map (pt D)) :
    Splits a b c D (y :: (A ++ y' :: B)) := by
  obtain ⟨-, hp, hh, hc⟩ := h
  rw [chain_two] at hc
  refine ⟨y * b * a * b :: (A ++ y' * b :: []), y' * b * a * b :: (B ++ y * b :: []),
    ⟨by simp, ?_, ?_, ?_⟩, ⟨by simp, ?_, ?_, ?_⟩, by simp; omega, ?_⟩
  · simp [pt, List.nodup_append, H.pb, h1] at hp h0 ⊢; grind
  · simp [List.nodup_append, hx_b H, hx_a H] at hh ⊢; grind
  · rw [chain_two, seg_nil, adj_b H]
    exact ⟨(hc.1.head fun w hw => (adj_third H).2 hw).tail (fun w hw => (adj_b H).2 hw)
      fun _ _ h => h, h1.symm⟩
  · simp [pt, List.nodup_append, H.pb] at hp h0 ⊢; grind
  · simp [List.nodup_append, hx_b H, hx_a H] at hh ⊢; grind
  · rw [chain_two, seg_nil, adj_b H]
    exact ⟨(hc.2.head fun w hw => (adj_third H).2 hw).tail (fun w hw => (adj_b H).2 hw)
      fun _ _ h => h, h1⟩
  · intro T₁ T₂ e1 e2
    rw [chain_two] at e1 e2 ⊢
    exact ⟨(e1.1.head fun w hw => (nar_third H).1 hw).tail
        (fun w hw => Nar.mono (by omega) _ _ ((nar_b H).1 hw)) (Nar.mono (by omega)),
      (e2.1.head fun w hw => (nar_third H).1 hw).tail
        (fun w hw => Nar.mono (by omega) _ _ ((nar_b H).1 hw)) (Nar.mono (by omega))⟩

/-- A hexagon off the cycle contains the third points of two hexagons of the cycle. -/
lemma split_uu1 (h : Cyc a b D (y :: (A ++ y' :: B))) {q : G}
    (h1 : (q : G ⧸ D) = (y * b * a : G)) (h2 : ((q * a : G) : G ⧸ D) = (y' * b * a : G))
    (h0 : ((y * b * a : G) : G ⧸ D) ∉ (y :: (A ++ y' :: B)).map (pt D))
    (h0' : ((y' * b * a : G) : G ⧸ D) ∉ (y :: (A ++ y' :: B)).map (pt D))
    (h3 : hx a b q ∉ (y :: (A ++ y' :: B)).map (hx a b)) :
    Splits a b c D (y :: (A ++ y' :: B)) := by
  have h01 : ((y * b * a : G) : G ⧸ D) ≠ (y' * b * a : G) := by
    rw [← h1, ← h2]; exact H.ne1 q
  obtain ⟨-, hp, hh, hc⟩ := h
  rw [chain_two] at hc
  refine ⟨y * b * a * b :: (A ++ y' * b :: [q * a]), y' * b * a * b :: (B ++ y * b :: [q]),
    ⟨by simp, ?_, ?_, ?_⟩, ⟨by simp, ?_, ?_, ?_⟩, by simp; omega, ?_⟩
  · simp [pt, List.nodup_append, H.pb, h2] at hp h0 h0' h01 ⊢; grind
  · simp [List.nodup_append, hx_b H, hx_a H] at hh h3 ⊢; grind
  · rw [chain_two, seg_cons, seg_nil, adj_b H]
    exact ⟨(hc.1.head fun w hw => (adj_third H).2 hw).tail (fun w hw => (adj_b H).2 hw)
      fun _ _ h => h, h2.symm, by unfold Adj; rw [H.aa, h1]⟩
  · simp [pt, List.nodup_append, H.pb, h1] at hp h0 h0' h01 ⊢; grind
  · simp [List.nodup_append, hx_b H, hx_a H] at hh h3 ⊢; grind
  · rw [chain_two, seg_cons, seg_nil, adj_b H]
    exact ⟨(hc.2.head fun w hw => (adj_third H).2 hw).tail (fun w hw => (adj_b H).2 hw)
      fun _ _ h => h, h1.symm, h2⟩
  · intro T₁ T₂ e1 e2
    rw [chain_two] at e1 e2 ⊢
    exact ⟨(e1.1.head fun w hw => (nar_third H).1 hw).tail
        (fun w hw => Nar.mono (by omega) _ _ ((nar_b H).1 hw)) (Nar.mono (by omega)),
      (e2.1.head fun w hw => (nar_third H).1 hw).tail
        (fun w hw => Nar.mono (by omega) _ _ ((nar_b H).1 hw)) (Nar.mono (by omega))⟩

/-! ### Short cycles -/

lemma letter_mem {x y : G} (h : Adj a D x y) : (x * a)⁻¹ * y ∈ D := QuotientGroup.eq.1 h

lemma letter_ne {x y : G} (h : hx a b x ≠ hx a b y) : (x * a)⁻¹ * y ≠ 1 ∧ (x * a)⁻¹ * y ≠ b := by
  constructor <;> intro h1 <;> apply h
  · rw [← inv_mul_eq_one.1 h1, hx_a H]
  · rw [inv_mul_eq_iff_eq_mul.1 h1, hx_b H, hx_a H]

/-- A cycle has at least 5 hexagons. -/
lemma Cyc.five (hG : NoShort a b D) {l : List G} (h : Cyc a b D l) : 5 ≤ l.length := by
  by_contra hl
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have key : ∀ x y, a * ((x * a)⁻¹ * y) = x⁻¹ * y := fun x y => by
    rw [mul_inv_rev, ia, ← mul_assoc, ← mul_assoc, H.a2, one_mul]
  obtain ⟨hn, hp, hh, hc⟩ := h
  have L : ∀ x y, Adj a D x y → hx a b x ≠ hx a b y →
      (x * a)⁻¹ * y ∈ D ∧ (x * a)⁻¹ * y ≠ 1 ∧ (x * a)⁻¹ * y ≠ b :=
    fun x y h h' => ⟨letter_mem H h, letter_ne H h'⟩
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact hn rfl
  · rw [chain_one, seg_nil] at hc
    exact H.ne1 x hc.symm
  · simp only [chain_one, seg_cons, seg_nil] at hc
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false] at hh
    refine hG [(x * a)⁻¹ * y, (y * a)⁻¹ * x] (by simp) (by simp) ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨L _ _ hc.1 (by tauto), L _ _ hc.2 (by tauto)⟩
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, key]; group
  · simp only [chain_one, seg_cons, seg_nil] at hc
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false] at hh
    refine hG [(x * a)⁻¹ * y, (y * a)⁻¹ * z, (z * a)⁻¹ * x] (by simp) (by simp) ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨L _ _ hc.1 (by tauto), L _ _ hc.2.1 (by tauto), L _ _ hc.2.2 (by tauto)⟩
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, key]; group
  · simp only [chain_one, seg_cons, seg_nil] at hc
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false] at hh
    refine hG [(x * a)⁻¹ * y, (y * a)⁻¹ * z, (z * a)⁻¹ * w, (w * a)⁻¹ * x] (by simp) (by simp) ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨L _ _ hc.1 (by tauto), L _ _ hc.2.1 (by tauto), L _ _ hc.2.2.1 (by tauto),
        L _ _ hc.2.2.2 (by tauto)⟩
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, key]; group
  · simp at hl

/-! ### The shortest cycle with a wide turn -/

/-- The cycles with a turn of at least `κ (L - 4)`. -/
def Wide (a b c : G) (D : Subgroup G) (κ : ℕ) (l : List G) : Prop :=
  Cyc a b D l ∧ ¬ Cycle.Chain (Nar a b c (κ * (l.length - 4))) (l : Cycle G)

/-- **Lemma 3**: a shortest one does not split. -/
lemma no_split (hG : NoShort a b D) {κ : ℕ} {l : List G} (h : Wide a b c D κ l)
    (hmin : ∀ l', Wide a b c D κ l' → l.length ≤ l'.length) : ¬ Splits a b c D l := by
  rintro ⟨l₁, l₂, h1, h2, hl, h3⟩
  have k1 := h1.five H hG
  have k2 := h2.five H hG
  have e1 : Cycle.Chain (Nar a b c (κ * (l₁.length - 4))) (l₁ : Cycle G) := by
    by_contra hn; have := hmin l₁ ⟨h1, hn⟩; omega
  have e2 : Cycle.Chain (Nar a b c (κ * (l₂.length - 4))) (l₂ : Cycle G) := by
    by_contra hn; have := hmin l₂ ⟨h2, hn⟩; omega
  refine h.2 ((h3 _ _ e1 e2).imp (Nar.mono ?_))
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

lemma Wide.rot {κ : ℕ} {l l' : List G} (h : Wide a b c D κ l) (hr : l ~r l') : Wide a b c D κ l' := by
  refine ⟨h.1.rot hr, ?_⟩
  rw [← (Cycle.coe_eq_coe (α := G)).2 hr, ← hr.perm.length_eq]; exact h.2

/-- What minimality gives, for all pairs of steps of the cycle. -/
structure Chordless (a b : G) (D : Subgroup G) (l : List G) : Prop where
  pu0 : ∀ y ∈ l, ∀ y' ∈ l, ((y * b * a : G) : G ⧸ D) ≠ y'
  uu0 : ∀ y ∈ l, ∀ y' ∈ l, y ≠ y' → ((y * b * a : G) : G ⧸ D) ≠ (y' * b * a : G)
  pp1 : ∀ y ∈ l, ∀ y' ∈ l, y ≠ y' → ∀ q : G, hx a b q ∉ l.map (hx a b) → (q : G ⧸ D) = y →
    ((q * a : G) : G ⧸ D) ≠ y'
  pu1 : ∀ y ∈ l, ∀ y' ∈ l, ∀ q : G, hx a b q ∉ l.map (hx a b) → (q : G ⧸ D) = y →
    ((q * a : G) : G ⧸ D) ≠ (y' * b * a : G)
  uu1 : ∀ y ∈ l, ∀ y' ∈ l, y ≠ y' → ∀ q : G, hx a b q ∉ l.map (hx a b) →
    (q : G ⧸ D) = (y * b * a : G) → ((q * a : G) : G ⧸ D) ≠ (y' * b * a : G)
  pp2 : ∀ y ∈ l, ∀ y' ∈ l, y ≠ y' → ∀ q r : G, hx a b q ∉ l.map (hx a b) →
    hx a b r ∉ l.map (hx a b) → hx a b q ≠ hx a b r → (q : G ⧸ D) = y →
    ((q * a : G) : G ⧸ D) = r → ((r * a : G) : G ⧸ D) ≠ y'

/-- Two different hexagons at one point share no other point. -/
lemma two_hex (hG : NoShort a b D) {q r : G} (h : (q : G ⧸ D) = r)
    (h' : ((q * a : G) : G ⧸ D) = (r * a : G)) : hx a b q = hx a b r := by
  by_contra hn
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have := Cyc.five H hG (l := [q, r * a]) ⟨by simp, by simpa [pt, h] using H.ne1 r,
    by simpa [hx_a H] using hn, by
      simp only [chain_one, seg_cons, seg_nil, Adj, H.aa]; exact ⟨h', h.symm⟩⟩
  simp at this

lemma chordless (hG : NoShort a b D) {κ : ℕ} {l : List G} (h : Wide a b c D κ l)
    (hmin : ∀ l', Wide a b c D κ l' → l.length ≤ l'.length) : Chordless a b D l := by
  have key : ∀ y ∈ l, ∀ y' ∈ l, y ≠ y' → ∃ A B, l ~r y :: (A ++ y' :: B) ∧
      Cyc a b D (y :: (A ++ y' :: B)) ∧ ¬ Splits a b c D (y :: (A ++ y' :: B)) := by
    intro y hy y' hy' hne
    obtain ⟨A, B, hr⟩ := exists_rot hy hy' hne
    refine ⟨A, B, hr, h.1.rot hr, no_split H hG (h.rot H hr) fun l' hl' => ?_⟩
    rw [← hr.perm.length_eq]; exact hmin l' hl'
  have mh : ∀ {l' : List G}, l ~r l' → ∀ {q}, hx a b q ∉ l.map (hx a b) →
      hx a b q ∉ l'.map (hx a b) := fun hr q hq h => hq ((hr.map _).mem_iff.2 h)
  have pu0 : ∀ y ∈ l, ∀ y' ∈ l, ((y * b * a : G) : G ⧸ D) ≠ y' := by
    intro y hy y' hy' h1
    have hne : y' ≠ y := by rintro rfl; exact H.ne2 _ h1.symm
    obtain ⟨A, B, hr, hc, hs⟩ := key y' hy' y hy hne
    exact hs (split_pu0 H hc h1)
  have mp : ∀ {l' : List G}, l ~r l' → ∀ y ∈ l, ((y * b * a : G) : G ⧸ D) ∉ l'.map (pt D) := by
    intro l' hr y hy h
    obtain ⟨y', hy', h1⟩ := List.mem_map.1 h
    exact pu0 y hy y' (hr.mem_iff.2 hy') h1.symm
  have uu0 : ∀ y ∈ l, ∀ y' ∈ l, y ≠ y' → ((y * b * a : G) : G ⧸ D) ≠ (y' * b * a : G) := by
    intro y hy y' hy' hne h1
    obtain ⟨A, B, hr, hc, hs⟩ := key y hy y' hy' hne
    exact hs (split_uu0 H hc h1 (mp hr y' hy'))
  have pp1 : ∀ y ∈ l, ∀ y' ∈ l, y ≠ y' → ∀ q : G, hx a b q ∉ l.map (hx a b) → (q : G ⧸ D) = y →
      ((q * a : G) : G ⧸ D) ≠ y' := by
    intro y hy y' hy' hne q hq h1 h2
    obtain ⟨A, B, hr, hc, hs⟩ := key y hy y' hy' hne
    exact hs (split_pp1 H hc h1 h2 (mh hr hq))
  refine ⟨pu0, uu0, pp1, ?_, ?_, ?_⟩
  · intro y hy y' hy' q hq h1 h2
    by_cases hne : y = y'
    · subst hne
      refine hq (List.mem_map.2 ⟨y, hy, ?_⟩)
      have := two_hex H hG (q := y * b) (r := q) (by rw [H.pb, h1]) h2.symm
      rw [← this, hx_b H]
    · obtain ⟨A, B, hr, hc, hs⟩ := key y hy y' hy' hne
      exact hs (split_pu1 H hc h1 h2 (mp hr y' hy') (mh hr hq))
  · intro y hy y' hy' hne q hq h1 h2
    obtain ⟨A, B, hr, hc, hs⟩ := key y hy y' hy' hne
    exact hs (split_uu1 H hc h1 h2 (mp hr y hy) (mp hr y' hy') (mh hr hq))
  · intro y hy y' hy' hne q r hq hr' hqr h1 h2 h3
    obtain ⟨A, B, hr, hc, hs⟩ := key y hy y' hy' hne
    refine hs (split_pp2 H hc h1 h2 h3 ?_ (mh hr hq) (mh hr hr') hqr)
    intro h4
    obtain ⟨z, hz, h5⟩ := List.mem_map.1 h4
    by_cases hyz : y = z
    · subst hyz
      exact H.ne1 q (h1.trans (Eq.trans h5 h2.symm))
    · exact pp1 y hy z (hr.mem_iff.2 hz) hyz q hq h1 (h2.trans h5.symm)

end

end OddOrders
