import FaceCycles.Perfect
import FaceCycles.Main
import FaceOverlap.Eight
import FaceOverlap.Fibre

/-! The Hamilton cycles of `lovasz/FACE_CYCLES.md` for faces that leave any number of cycles. -/

namespace FaceCycles

universe u

open Finset PathTheorem FaceOverlap
open HardCase hiding im
open HardCase.Pts (Kept)
open FaceSmall (faceNbrs unit blocked)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G}

lemma im_eq (N : Subgroup G) [N.Normal] :
    im N (Subgroup.closure ({b, c} : Set G)) = Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)} := by
  rw [im, MonoidHom.map_closure, Set.image_pair]; rfl

lemma exists_off [Finite G] {Z : Finset (G ⧸ D)} (h : Z.card < (nbrs a D).ncard) : ∃ p, p ∉ Z := by
  by_contra hn
  push Not at hn
  have h1 : (nbrs a D).ncard ≤ (Z : Set (G ⧸ D)).ncard := Set.ncard_le_ncard fun p _ => hn p
  rw [Set.ncard_coe_finset] at h1
  omega

/-- If `|Z| J < 2d`, some point is off the face. -/
lemma exists_off' [Finite G] {Z : Finset (G ⧸ D)} (hZ : IsFace a c D Z) (h2 : 2 ≤ (nbrs a D).ncard)
    (h : Z.card * (faceNbrs a c D).ncard < 2 * (nbrs a D).ncard) : ∃ p, p ∉ Z := by
  by_contra hn
  have h1 : faceNbrs a c D = nbrs a D := by
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, (hZ p).1 (by by_contra h'; exact hn ⟨p, h'⟩)⟩⟩
  rw [h1] at h
  have h3 : (nbrs a D).ncard ≤ Z.card := by
    by_contra h'; exact hn (exists_off (a := a) (by omega))
  nlinarith

/-- Umbrellas are the same in a quotient that has the same points. -/
lemma Fan.of_quot (N : Subgroup G) [hNn : N.Normal] (hN : N ≤ D) (ha : a * a = 1)
    (F : Fan (a : G ⧸ N) (b : G ⧸ N) (im N D) (r : G ⧸ N)) : Fan a b D r := by
  have mem : ∀ {x : G}, (x : G ⧸ N) ∈ im N D ↔ x ∈ D := fun {x} => by
    constructor
    · rintro ⟨y, hy, e⟩
      have := D.mul_mem hy (hN (QuotientGroup.eq.1 e))
      simpa using this
    · exact fun h => ⟨x, h, rfl⟩
  have hNt : N ≤ turn a b D := fun n hn => by
    refine turn_lap (hN hn) ?_
    have := hNn.conj_mem n hn a
    rw [inv_eq_of_mul_eq_one_left ha] at this
    exact hN this
  have mt : ∀ {x : G}, (x : G ⧸ N) ∈ turn (a : G ⧸ N) (b : G ⧸ N) (im N D) ↔ x ∈ turn a b D := fun {x} => by
    have e : turn (a : G ⧸ N) (b : G ⧸ N) (im N D) = im N (turn a b D) := by
      refine le_antisymm ?_ ?_
      · rw [turn, Subgroup.closure_le]
        rintro _ (rfl | ⟨⟨y, hy, rfl⟩, h⟩)
        · exact ⟨b, turn_b, rfl⟩
        · exact ⟨y, turn_lap hy ((mem (x := a * y * a)).1 h), rfl⟩
      · rw [im, turn, MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨y, (rfl | ⟨h1, h2⟩), rfl⟩
        · exact turn_b
        · exact turn_lap (mem.2 h1) ((mem (x := a * y * a)).2 h2)
    rw [e]
    constructor
    · rintro ⟨y, hy, e⟩
      have := (turn a b D).mul_mem hy (hNt (QuotientGroup.eq.1 e))
      simpa using this
    · exact fun h => ⟨x, h, rfl⟩
  have eq : ∀ {x y : G}, (((x : G) : G ⧸ N) : (G ⧸ N) ⧸ im N D) = ((y : G) : G ⧸ N) → (x : G ⧸ D) = y := fun {x y} h =>
    QuotientGroup.eq.2 ((mem (x := x⁻¹ * y)).1 (QuotientGroup.eq.1 h))
  refine ⟨mem.1 F.mem, (mem (x := a * r * a)).1 F.mem', fun x hx h => ?_, fun x hx y hy h1 h2 => ?_⟩
  · rcases F.third x (mem.2 hx) ((mem (x := a * x * a)).2 h) with h | h
    · exact Or.inl (eq (x := x * b * a) (y := b * a) h)
    · exact Or.inr (eq (x := x * b * a) (y := r * b * a) h)
  · exact (mt (x := x⁻¹ * y)).1 (F.index x (mem.2 hx) y (mem.2 hy) (fun h => h1 (mt.1 h)) fun h => h2 (mt.1 h))

/-- a number `u` with `(bc)^(|bc|/k) = (ac)^u` -/
lemma exists_u [Finite G] (a b c : G) : ∃ u : ℤ, (b * c) ^ (orderOf (b * c) /
    Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G)) = (a * c) ^ u := by
  set K := (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) with hK
  have hle : K ≤ Subgroup.zpowers (b * c) := inf_le_right
  have h1 := (K.subgroupOf (Subgroup.zpowers (b * c))).pow_index_mem ⟨b * c, Subgroup.mem_zpowers _⟩
  have h2 := (K.subgroupOf (Subgroup.zpowers (b * c))).card_mul_index
  have h3 : Nat.card (K.subgroupOf (Subgroup.zpowers (b * c))) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  rw [h3, Nat.card_zpowers] at h2
  rw [← h2, Nat.mul_div_cancel_left _ Nat.card_pos]
  obtain ⟨u, hu⟩ := (Subgroup.mem_subgroupOf.1 h1).1
  exact ⟨u, by simpa using hu.symm⟩

/-- a path with two edges `x y`, `y x'` among the points off the face, each edge on a triple with a point of the
face: in the graph `H` of the page some point has at least two neighbours -/
def HasPath (a b c : G) (D : Subgroup G) : Prop :=
  ∃ x y x' : G ⧸ D, y ≠ x ∧ y ≠ x' ∧ x ≠ x' ∧
    (∀ p ∈ ({x, y, x'} : Set (G ⧸ D)), ¬ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p) ∧
    (∃ g, x ∈ tri a b D g ∧ y ∈ tri a b D g ∧ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) ∈ tri a b D g) ∧
    ∃ g, y ∈ tri a b D g ∧ x' ∈ tri a b D g ∧ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) ∈ tri a b D g

/-- A forest of `G/N` that joins everything to `Z` and the points of a path makes `M_(1+ν)` of `G` perfect, where `ν` is
the number of points over a point. -/
lemma perfect_path [Fintype G] (H : Pts a b c D) (N : Subgroup G) [N.Normal] (hK : Fixes N D)
    {Z : Finset ((G ⧸ N) ⧸ im N D)} {x y x' : (G ⧸ N) ⧸ im N D} (hyx : y ≠ x) (hyx' : y ≠ x') (hxx : x ≠ x')
    (hx : x ∉ Z) (hy : y ∉ Z) (hx' : x' ∉ Z)
    (h1 : ∃ g, x ∈ tri (a : G ⧸ N) b (im N D) g ∧ y ∈ tri (a : G ⧸ N) b (im N D) g ∧ ∃ z ∈ Z, z ∈ tri (a : G ⧸ N) b (im N D) g)
    (h2 : ∃ g, y ∈ tri (a : G ⧸ N) b (im N D) g ∧ x' ∈ tri (a : G ⧸ N) b (im N D) g ∧ ∃ z ∈ Z, z ∈ tri (a : G ⧸ N) b (im N D) g)
    {S : Finset (G ⧸ N)} (hS : JoinsAll (a : G ⧸ N) (b : G ⧸ N) ((Z ∪ {x, y, x'} : Finset _) : Set ((G ⧸ N) ⧸ im N D)) S)
    (hc : 2 * S.card + (Z ∪ {x, y, x'}).card = Nat.card ((G ⧸ N) ⧸ im N D)) :
    Perfect a b D (FaceOverlap.above N Z) (1 + (reps N D).card) := by
  set Z' := Z ∪ {x, y, x'} with hZ'
  have h0 : Z'.Nonempty := ⟨x, by simp [hZ']⟩
  have hZc : Z'.card = Z.card + 3 := by
    rw [hZ', card_union_of_disjoint, card_eq_three.2 ⟨x, y, x', hyx.symm, hxx, hyx', rfl⟩]
    rw [disjoint_left]
    intro p hp h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> contradiction
  obtain ⟨T, hT, hTc⟩ := lift (a := a) (b := b) N hK h0 hS hc
  have hab : ∀ Y : Finset ((G ⧸ N) ⧸ im N D), (univ.filter fun p : G ⧸ D => below N p ∈ Y) = FaceOverlap.above N Y := fun _ => rfl
  rw [hab] at hT hTc
  have mab : ∀ {Y : Finset ((G ⧸ N) ⧸ im N D)} {p : G ⧸ D}, p ∈ FaceOverlap.above N Y ↔ below N p ∈ Y := fun {Y p} => by
    simp [FaceOverlap.above]
  have cab : ∀ Y, (FaceOverlap.above N Y).card = (reps N D).card * Y.card := fun Y => card_above N hK Y
  obtain ⟨g₁, h1x, h1y, z₁, hz₁, h1z⟩ := h1
  obtain ⟨g₂, h2y, h2x, z₂, hz₂, h2z⟩ := h2
  obtain ⟨e₁, rfl⟩ := QuotientGroup.mk_surjective g₁
  obtain ⟨e₂, rfl⟩ := QuotientGroup.mk_surjective g₂
  obtain ⟨X, hX, rfl⟩ := (tri_below N).1 h1x
  obtain ⟨Y, hY, rfl⟩ := (tri_below N).1 h1y
  obtain ⟨s₁, hs₁, rfl⟩ := (tri_below N).1 h1z
  obtain ⟨Y₂, hY₂, hYY⟩ := (tri_below N).1 h2y
  obtain ⟨X₂, hX₂, rfl⟩ := (tri_below N).1 h2x
  obtain ⟨s₂, hs₂, rfl⟩ := (tri_below N).1 h2z
  obtain ⟨m, hm, rfl⟩ := below_ex N hYY
  have sm : ∀ (n g : G) {p : G ⧸ D}, p ∈ tri a b D g → n • p ∈ tri a b D (n * g) := fun n g p h =>
    (Pts.mem_tri_smul (a := a) (b := b) n g p).2 h
  have bn : ∀ {n : G}, n ∈ N → ∀ p : G ⧸ D, below N (n • p) = below N p := fun hn p => below_n N hn p
  let R := {n // n ∈ reps N D}
  have rN : ∀ n : R, n.1 ∈ N := fun n => reps_mem N n.2
  let v : T ⊕ R × Bool → G := Sum.elim (fun t => t.1) fun q => if q.2 then q.1.1 * (m * e₂) else q.1.1 * e₁
  let ix : T ⊕ R × Bool → Option R := Sum.elim (fun _ => none) fun q => if q.2 then some q.1 else none
  have kept2 : ∀ {g : G} {p q : G ⧸ D}, p ∈ tri a b D g → q ∈ tri a b D g → p ≠ q → p ∉ FaceOverlap.above N Z → q ∉ FaceOverlap.above N Z →
      Kept a b D (FaceOverlap.above N Z) g := fun {g p q} hp hq hpq hp' hq' => by
    unfold Kept
    have h3 : ((tri a b D g).filter fun p => p ∈ FaceOverlap.above N Z) ⊆ (tri a b D g \ {p, q}) := fun t ht => by
      simp only [mem_filter] at ht
      simp only [mem_sdiff, mem_insert, mem_singleton]
      refine ⟨ht.1, ?_⟩
      rintro (rfl | rfl)
      exacts [hp' ht.2, hq' ht.2]
    have h4 := card_le_card h3
    rw [card_sdiff_of_subset (by simp [insert_subset_iff, hp, hq]), H.tri_card, card_pair hpq] at h4
    convert h4
  have nab : ∀ {n : G}, n ∈ N → ∀ {p : G ⧸ D}, below N p ∉ Z → n • p ∉ FaceOverlap.above N Z := fun hn p hp h =>
    hp (by have := mab.1 h; rwa [bn hn] at this)
  have hYX : ∀ n : G, n • X ≠ n • m • Y₂ := fun n h => hyx (by rw [← MulAction.injective n h])
  have hYX' : ∀ {n : G}, n ∈ N → n • m • Y₂ ≠ n • m • X₂ := fun {n} hn h => hyx' (by
    rw [MulAction.injective n h, bn hm])
  refine ⟨Option R, T ⊕ R × Bool, inferInstance, inferInstance, v, ix, ?_, ?_, fun Q hQ => ?_, ?_⟩
  · rw [Fintype.card_option, Fintype.card_coe, add_comm]
  · rintro (t | ⟨n, _ | _⟩)
    · have h0' : (FaceOverlap.above N Z').Nonempty := ⟨X, mab.2 (by simp [hZ'])⟩
      refine le_trans (card_le_card fun p hp => ?_) (kept_of_joins h0' hT hTc t.2)
      simp only [mem_filter] at hp ⊢
      exact ⟨hp.1, mab.2 (mem_union_left _ (mab.1 hp.2))⟩
    · exact kept2 (sm _ _ hX) (sm _ _ hY) (hYX _) (nab (rN n) hx) (nab (rN n) hy)
    · have h5 := sm n.1 (m * e₂) (sm m e₂ hY₂)
      have h6 := sm n.1 (m * e₂) (sm m e₂ hX₂)
      exact kept2 h5 h6 (hYX' (rN n)) (nab (rN n) hy) (nab (rN n) (by rw [bn hm]; exact hx'))
  · -- everything over the path and all special points are related
    have off : ∀ (i : Option R) {p : G ⧸ D}, below N p ∉ Z → sp (FaceOverlap.above N Z) i p = sp (FaceOverlap.above N Z) none p := fun i p hp => by
      rw [sp_out fun h => hp (mab.1 h), sp_out fun h => hp (mab.1 h)]
    have on : ∀ (i : Option R) {p : G ⧸ D}, below N p ∈ Z → sp (FaceOverlap.above N Z) i p = Sum.inr i := fun i p hp =>
      sp_in (mab.2 hp)
    let f : G ⧸ D → _ := sp (FaceOverlap.above N Z) (none : Option R)
    have q1 : ∀ n : R, Q (Sum.inr none) (f (n.1 • X)) ∧ Q (Sum.inr none) (f (n.1 • m • Y₂)) := fun n => by
      have h3 := hQ (Sum.inr (n, false)) _ (sm n.1 e₁ hs₁)
      have h4 := h3 _ (sm n.1 e₁ hX)
      have h5 := h3 _ (sm n.1 e₁ hY)
      have e : sp (FaceOverlap.above N Z) none (n.1 • s₁) = Sum.inr (none : Option R) := on _ (by rw [bn (rN n)]; exact hz₁)
      change Q (sp (FaceOverlap.above N Z) none (n.1 • s₁)) _ at h4
      change Q (sp (FaceOverlap.above N Z) none (n.1 • s₁)) _ at h5
      rw [e] at h4 h5
      exact ⟨h4, h5⟩
    have q2 : ∀ n : R, Q (Sum.inr (some n)) (f (n.1 • m • Y₂)) ∧ Q (Sum.inr (some n)) (f (n.1 • m • X₂)) := fun n => by
      have h3 := hQ (Sum.inr (n, true)) _ (sm n.1 (m * e₂) (sm m e₂ hs₂))
      have h4 := h3 _ (sm n.1 (m * e₂) (sm m e₂ hY₂))
      have h5 := h3 _ (sm n.1 (m * e₂) (sm m e₂ hX₂))
      change Q (sp (FaceOverlap.above N Z) (some n) (n.1 • m • s₂)) (sp (FaceOverlap.above N Z) (some n) _) at h4
      change Q (sp (FaceOverlap.above N Z) (some n) (n.1 • m • s₂)) (sp (FaceOverlap.above N Z) (some n) _) at h5
      rw [on _ (by rw [bn (rN n), bn hm]; exact hz₂), off _ (by rw [bn (rN n)]; exact hy)] at h4
      rw [on _ (by rw [bn (rN n), bn hm]; exact hz₂), off _ (by rw [bn (rN n), bn hm]; exact hx')] at h5
      exact ⟨h4, h5⟩
    have q3 : ∀ i : Option R, Q (Sum.inr none) (Sum.inr i) := fun i => by
      cases i with
      | none => exact Q.refl _
      | some n => exact Q.trans (q1 n).2 (Q.symm (q2 n).1)
    -- a point over one of the three points
    have rep : ∀ {p q : G ⧸ D}, below N p = below N q → ∃ n : R, p = n.1 • q := fun {p q} h => by
      obtain ⟨n, hn, rfl⟩ := below_ex N h.symm
      obtain ⟨r, hr, hd⟩ := reps_ex N (D := D) hn
      refine ⟨⟨r, hr⟩, ?_⟩
      have := fix_smul N hK (N.mul_mem (N.inv_mem (reps_mem N hr)) hn) hd q
      change n • q = r • q
      rw [mul_smul, inv_smul_eq_iff] at this
      exact this
    have q4 : ∀ p ∈ FaceOverlap.above N Z', Q (Sum.inr none) (f p) := fun p hp => by
      have := mab.1 hp
      simp only [hZ', mem_union, mem_insert, mem_singleton] at this
      rcases this with h | h | h | h
      · rw [show f p = Sum.inr none from on _ h]
      · obtain ⟨n, rfl⟩ := rep h; exact (q1 n).1
      · obtain ⟨n, rfl⟩ := rep h; exact (q1 n).2
      · obtain ⟨n, rfl⟩ := rep (h.trans (bn hm X₂).symm)
        exact Q.trans (q3 (some n)) (q2 n).2
    have key := hT (Setoid.comap f Q) ⟨fun p hp q hq => Q.trans (Q.symm (q4 p (mem_coe.1 hp))) (q4 q (mem_coe.1 hq)),
      fun g hg => ⟨hQ (Sum.inl ⟨g, hg⟩) _ (by simp [v, tri]) _ (by simp [v, tri]),
        hQ (Sum.inl ⟨g, hg⟩) _ (by simp [v, tri]) _ (by simp [v, tri])⟩⟩
    have q5 : ∀ w : {p // p ∉ FaceOverlap.above N Z} ⊕ Option R, Q (Sum.inr none) w := by
      have hX' : X ∈ FaceOverlap.above N Z' := mab.2 (by simp [hZ'])
      rintro (⟨p, hp⟩ | i)
      · have := Q.trans (q4 X hX') (key X p)
        rwa [show f p = _ from sp_out hp] at this
      · exact q3 i
    exact fun p q => Q.trans (Q.symm (q5 p)) (q5 q)
  · have h3 := card_add_card_compl (FaceOverlap.above N Z)
    rw [← Nat.card_eq_fintype_card, cab] at h3
    rw [cab, hZc, mul_add] at hTc
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_bool]
    omega

end

section statements
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

/-- Theorem E for systems that come from a quotient `G/N` with `K ≤ N ≤ ⟨ac⟩`. `Z` is the face of `G/N`, it has `l`
points. -/
lemma hamilton_cycle_of_above (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.zpowers (a * c))
    (hKN : Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) ≤ N) (u : ℤ) (k l : ℕ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hu : (b * c) ^ (orderOf (b * c) / k) = (a * c) ^ u)
    (hl : orderOf ((a * c : G) : G ⧸ N) = l)
    (haD : (a : G ⧸ N) ∉ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})
    (h : ∀ Z : Finset ((G ⧸ N) ⧸ im N (Subgroup.closure ({b, c} : Set G))),
      IsFace (a : G ⧸ N) (c : G ⧸ N) (im N (Subgroup.closure ({b, c} : Set G))) Z → Z.card = l →
      Pts (a : G ⧸ N) (b : G ⧸ N) (c : G ⧸ N) (im N (Subgroup.closure ({b, c} : Set G))) →
      Pts a b c (Subgroup.closure ({b, c} : Set G)) → Fixes N (Subgroup.closure ({b, c} : Set G)) →
      (∃ χ : G →* ℤˣ, χ a = -1 ∧ χ b = -1 ∧ χ c = -1) →
      Even (Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G))) → (FaceOverlap.above N Z).card * k = orderOf (a * c) →
      (Even (orderOf (a * c)) → Even (Int.gcd (orderOf (a * c)) (u - 1) + ((FaceOverlap.above N Z).card + 1))) →
      (∃ p, p ∉ Z) ∧ ∃ m, 0 < m ∧ m ≤ Int.gcd (orderOf (a * c)) (u - 1) ∧
        Even (Int.gcd (orderOf (a * c)) (u - 1) + m) ∧
        Perfect a b (Subgroup.closure ({b, c} : Set G)) (FaceOverlap.above N Z) m) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_perfect a b c ha hb hc hab hac hbc hgen h3 u k hk hu fun Z' hZ' H hrefl hχ hv hZc hpar => ?_
  have I := invs_of_order ha hb hc hab hac hbc
  rw [← im_eq] at haD
  obtain ⟨hK, HQ, Z, hZm, hZl, hZG⟩ := quot_face I hgen H.toHex N hN hKN hrefl _ rfl haD
  obtain rfl : Z' = FaceOverlap.above N Z := by
    ext p; rw [FaceOverlap.above, mem_filter]; rw [hZ' p, hZG p]; simp
  have hf : IsFace (a : G ⧸ N) (c : G ⧸ N) (im N (Subgroup.closure ({b, c} : Set G))) Z := fun p => by
    have e : Subgroup.closure ({(a : G ⧸ N), (c : G ⧸ N)} : Set (G ⧸ N)) =
        (Subgroup.closure ({a, c} : Set G)).map (QuotientGroup.mk' N) := by
      rw [MonoidHom.map_closure, Set.image_pair]; rfl
    rw [hZm, e]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  obtain ⟨⟨p, hp⟩, h⟩ := h Z hf (hZl.trans hl) HQ H hK hχ hv hZc hpar
  obtain ⟨q, rfl⟩ := below_surj N p
  exact ⟨⟨q, fun h => hp (by simpa [FaceOverlap.above] using h)⟩, h⟩

/-- **A forest for one cycle is enough for any number of cycles.** Let `K = ⟨ac⟩ ∩ ⟨bc⟩ ≤ N ≤ ⟨ac⟩` with `N` normal,
and let `l` be the order of `ac` in `G/N`. A forest of triples of `G/N` that joins all points to the face, merged to one
point, gives a Hamilton cycle of `G`, if some point is not on the face. This is `FaceOverlap.hamilton_cycle_of_forest`
without the condition that the face leaves one cycle. -/
theorem hamilton_cycle_of_forest_all (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.zpowers (a * c))
    (hKN : Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) ≤ N) (l : ℕ)
    (hl : orderOf ((a * c : G) : G ⧸ N) = l)
    (haD : (a : G ⧸ N) ∉ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})
    (hF : ∀ Z : Finset ((G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}),
      IsFace (a : G ⧸ N) (c : G ⧸ N) (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}) Z → Z.card = l →
      Pts (a : G ⧸ N) (b : G ⧸ N) (c : G ⧸ N) (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}) →
      (∃ p, p ∉ Z) ∧ ∃ S : Finset (G ⧸ N), JoinsAll (a : G ⧸ N) (b : G ⧸ N)
          (Z : Set ((G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})) S ∧
        2 * S.card + Z.card = Nat.card ((G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨u, hu⟩ := exists_u a b c
  refine hamilton_cycle_of_above a b c ha hb hc hab hac hbc hgen h3 N hN hKN u _ l rfl hu hl haD
    fun Z hZ hZc HQ _ hK _ hv hZa hpar => ?_
  rw [← im_eq] at hF
  obtain ⟨hU, S, hS, hSc⟩ := hF Z hZ hZc HQ
  have hZ0 : Z.Nonempty := ⟨_, (hZ _).2 ⟨1, Subgroup.one_mem _, rfl⟩⟩
  obtain ⟨T, hT, hTc⟩ := lift (a := a) (b := b) N hK hZ0 hS hSc
  have hab : (univ.filter fun p : G ⧸ Subgroup.closure ({b, c} : Set G) => below N p ∈ Z) = FaceOverlap.above N Z := rfl
  rw [hab] at hT hTc
  have he : Even (FaceOverlap.above N Z).card := by
    rw [← hTc, Nat.even_add] at hv
    exact hv.1 (even_two_mul _)
  have hg := hpar (hZa ▸ he.mul_right _)
  have h0 : 0 < Int.gcd (orderOf (a * c)) (u - 1) := Int.gcd_pos_of_ne_zero_left _ (by have := orderOf_pos (a * c); omega)
  refine ⟨hU, 1, one_pos, h0, ?_, perfect_one ?_ hT hTc⟩
  · rw [Nat.even_add] at hg ⊢
    rw [hg, Nat.even_add_one, Nat.not_even_iff_odd]
    simp [he]
  · obtain ⟨z, hz⟩ := hZ0
    obtain ⟨p, rfl⟩ := below_surj N z
    exact ⟨p, by simpa [FaceOverlap.above] using hz⟩

/-- **Theorem E (1), `l ≤ d/2`**, of `lovasz/FACE_CYCLES.md`: Theorems 1 and 1' of `lovasz/FACE_OVERLAP.md` for any number
of cycles. A finite group `G` is generated by distinct involutions `a, b, c` with `(ab)³ = 1`. Let `N` be the largest
normal subgroup of `G` in `⟨ac⟩`. In `G/N` let `l` be the order of `ac`, let the points be the cosets of `⟨b, c⟩`, and let
`d` be the number of neighbours of a point. Let the number of points and `l` have the same parity and `2 ≤ l ≤ d/2`. If
`d ≥ 40`, or if `l ≥ 4` and `d ≥ 12`, or if `l ≥ 4` is even, the Cayley graph of `G` has a Hamilton cycle. -/
theorem hamilton_cycle_of_quotient_all (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (l d : ℕ)
    (N : Subgroup G) [N.Normal] (hN : N = (Subgroup.zpowers (a * c)).normalCore)
    (hl : orderOf ((a * c : G) : G ⧸ N) = l)
    (hd : {p : (G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)} |
      ∃ x ∈ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}, p = (x * (a : G ⧸ N) : G ⧸ N)}.ncard = d)
    (hv : Even (Nat.card ((G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}) + l))
    (hl2 : 2 ≤ l) (hld : 2 * l ≤ d)
    (h : 40 ≤ d ∨ 4 ≤ l ∧ (12 ≤ d ∨ Even l)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hKn := normal_K hgen (invs_of_order ha hb hc hab hac hbc)
  have hdeg : (nbrs (a : G ⧸ N) (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})).ncard = d := hd
  refine hamilton_cycle_of_forest_all a b c ha hb hc hab hac hbc hgen h3 N (hN ▸ Subgroup.normalCore_le _)
    (hN ▸ Subgroup.normal_le_normalCore.2 inf_le_left) l hl
    (notMem_of_degree (by omega)) fun Z hZ hZc HQ => ⟨exists_off (a := (a : G ⧸ N)) (by omega), ?_⟩
  rcases h with h | ⟨h4, h | h⟩
  · exact FaceAny.forest_all HQ (by omega) (hZc ▸ hv) (by omega) (Or.inr (by omega)) (by omega)
  · exact FaceAny.forest_all HQ (by omega) (hZc ▸ hv) (by omega) (Or.inl (by omega)) (by omega)
  · exact FaceAll.forest HQ ((Nat.even_add.1 hv).2 h) (hZc ▸ h) (by omega) (by omega)

/-- **Theorem C (1)** of `lovasz/FACE_CYCLES.md` **for any number of cycles** (Theorem E (1)):
`hamilton_cycle_of_reflection` without the condition that the face leaves one cycle. -/
theorem hamilton_cycle_of_reflection_all (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (l d J : ℕ)
    (N : Subgroup G) [N.Normal] (hN : N = (Subgroup.zpowers (a * c)).normalCore)
    (hl : orderOf ((a * c : G) : G ⧸ N) = l)
    (hd : {p : (G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)} |
      ∃ x ∈ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}, p = (x * (a : G ⧸ N) : G ⧸ N)}.ncard = d)
    (hJ : (faceNbrs (a : G ⧸ N) (c : G ⧸ N) (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})).ncard = J)
    (hv : Even (Nat.card ((G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}) + l))
    (j : ℤ) (hr : (a : G ⧸ N) * (((b : G ⧸ N) * c) ^ j * c) * a ∈ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})
    (hj : Int.gcd (j - 1) (orderOf ((b * c : G) : G ⧸ N)) ≤ 2) (hd8 : 8 ≤ d) (hlJ : l * J < 2 * d) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  have T : Tri a b c := ⟨I.a2, I.b2, I.c2, braid_of_pow I h3, hgen⟩
  refine ShortRel.reduce a b c ha hb hc hab hac hbc hgen h3 fun χ L => ?_
  have hKn := normal_K hgen I
  have hNle : N ≤ Subgroup.zpowers (a * c) := hN ▸ Subgroup.normalCore_le _
  have hker : N ≤ χ.ker := fun x hx => Tri.rot_even L.toPar.xa L.toPar.xc (hNle hx)
  have hdeg : (nbrs (a : G ⧸ N) (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})).ncard = d := hd
  refine hamilton_cycle_of_forest_all a b c ha hb hc hab hac hbc hgen h3 N hNle
    (hN ▸ Subgroup.normal_le_normalCore.2 inf_le_left) l hl
    (notMem_of_degree (by omega)) fun Z hZ hZc HQ => ?_
  have hlJ' : Z.card * (faceNbrs (a : G ⧸ N) (c : G ⧸ N) (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})).ncard <
      2 * (nbrs (a : G ⧸ N) (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})).ncard := by rw [hZc, hJ, hdeg]; exact hlJ
  have F := fan_of (T.quot N) (χ := QuotientGroup.lift N χ hker) L.toPar.xa L.toPar.xb L.toPar.xc hr hj
  exact ⟨exists_off' hZ (by omega) hlJ', face_forest HQ F (by omega) hZ (hZc ▸ hv) hlJ'⟩

/-- **Theorem 8** of `lovasz/FACE_OVERLAP.md` **for any number of cycles** (Theorem E (1)): `FaceOverlap.theorem8` without
the condition that the face leaves one cycle. -/
theorem theorem8_all (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (l d : ℕ)
    (N : Subgroup G) [N.Normal] (hN : N = (Subgroup.zpowers (a * c)).normalCore)
    (hl : orderOf ((a * c : G) : G ⧸ N) = l)
    (D : Subgroup (G ⧸ N)) (hD : D = Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})
    (hd : (nbrs (a : G ⧸ N) D).ncard = d) (h40 : 40 ≤ d) (hv : Even (Nat.card ((G ⧸ N) ⧸ D) + l))
    (Z : Finset ((G ⧸ N) ⧸ D)) (hZ : IsFace (a : G ⧸ N) (c : G ⧸ N) D Z)
    (hl5 : 6 * l < 5 * d) (h1 : ∀ p ∉ Z, 2 * zeta (a : G ⧸ N) Z p + 8 ≤ d)
    (hZ1 : ∃ g, Kept (a : G ⧸ N) (b : G ⧸ N) D Z g ∧ ∃ q ∈ tri (a : G ⧸ N) (b : G ⧸ N) D g, q ∈ Z)
    (hs : 3 * l + 20 ≤ 2 * d ∨ 90 * blocked (a : G ⧸ N) (b : G ⧸ N) D Z + 99 * d * unit (a : G ⧸ N) D ≤
      10 * (d * d) * unit (a : G ⧸ N) D) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hKn := normal_K hgen (invs_of_order ha hb hc hab hac hbc)
  subst hD
  subst hd
  refine hamilton_cycle_of_forest_all a b c ha hb hc hab hac hbc hgen h3 N
    (hN ▸ Subgroup.normalCore_le _) (hN ▸ Subgroup.normal_le_normalCore.2 inf_le_left) l
    hl (notMem_of_degree (by omega)) fun Z' hZ' hZc HQ => ?_
  obtain rfl : Z' = Z := by ext p; rw [hZ p, hZ' p]
  rw [← hZc] at hv hl5 hs
  refine ⟨?_, theorem5 HQ h40 hv h1 hZ1 hl5 (hs.imp id fun h => ?_)⟩
  · obtain ⟨g, hg, -⟩ := hZ1
    by_contra hn
    push Not at hn
    have h4 := (kept_iff HQ).1 hg
    exact h4.1 ⟨hn _, hn _⟩
  · have h2 := Nat.mul_le_mul_right (unit (a : G ⧸ N) (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}))
      (phi0_ge (by omega : 4 ≤ (nbrs (a : G ⧸ N) (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})).ncard))
    nlinarith

/-- Faces with the same number of points in `G` as in a quotient: one or two cycles, by parity. -/
lemma hamilton_cycle_of_both (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (heven : Even (orderOf (a * c))) (k l : ℕ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hl : l * k = orderOf (a * c))
    (h : ∀ Z, IsFace a c (Subgroup.closure ({b, c} : Set G)) Z → Pts a b c (Subgroup.closure {b, c}) →
      (∃ χ : G →* ℤˣ, χ a = -1 ∧ χ b = -1 ∧ χ c = -1) →
      Even (Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G))) → Z.card = l →
      (∃ p, p ∉ Z) ∧
      (Even (Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G)) + Z.card) → ∃ S : Finset G,
        JoinsAll a b (Z : Set (G ⧸ Subgroup.closure ({b, c} : Set G))) S ∧
        2 * S.card + Z.card = Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G))) ∧
      (Odd (Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G)) + Z.card) →
        ∃ S : Finset ({g // Face.nZ (tri a b (Subgroup.closure ({b, c} : Set G))) Z g ≤ 1} × Bool),
          (∀ x y, joinS (tr2 (tri a b (Subgroup.closure ({b, c} : Set G))) Z) (S : Set _) x y) ∧
          2 * S.card + Z.card = Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G)) + 1)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  subst hk
  obtain ⟨u, hu⟩ := exists_u a b c
  refine hamilton_cycle_of_perfect a b c ha hb hc hab hac hbc hgen h3 u _ rfl hu fun Z hZ H _ hχ hv hZc hpar => ?_
  have hZl : Z.card = l := Nat.eq_of_mul_eq_mul_right Nat.card_pos (hZc.trans hl.symm)
  have hg := hpar heven
  have h0 : 0 < Int.gcd (orderOf (a * c)) (u - 1) := Int.gcd_pos_of_ne_zero_left _ (by have := orderOf_pos (a * c); omega)
  obtain ⟨hU, h1, h2⟩ := h Z hZ H hχ hv hZl
  refine ⟨hU, ?_⟩
  rcases Nat.even_or_odd Z.card with he | ho
  · obtain ⟨S, hS, hSc⟩ := h1 (hv.add he)
    refine ⟨1, one_pos, h0, ?_, perfect_one ⟨_, (hZ _).2 ⟨1, Subgroup.one_mem _, rfl⟩⟩ hS hSc⟩
    rw [Nat.even_iff] at hg he ⊢; omega
  · obtain ⟨S, hS, hSc⟩ := h2 (hv.add_odd ho)
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff] at hg
    exact ⟨2, two_pos, by omega, by rw [Nat.even_iff]; omega, perfect_two hS hSc⟩

/-- **Theorem A** of `lovasz/FACE_CYCLES.md`, **for any number of cycles** (Theorem E (2)). A finite group `G` is generated
by distinct involutions `a, b, c` with `(ab)³ = 1`, and `|ac|` is even. The points are the cosets of `D = ⟨b, c⟩`; `d ≥ 18`
is the number of neighbours of a point, `J` the number of neighbours of the point `D` on the face `⟨a, c⟩`, and the face
has `l = |ac|/k` points, `k` the order of `⟨ac⟩ ∩ ⟨bc⟩`. If `4 ≤ l ≤ d/2` and `15 J + 8 < 4 d`, the Cayley graph of `G`
has a Hamilton cycle. The page assumes `ν = 1`, so that `l` and `d` are the same in `G/N'`; here they are counted in `G`,
and `ν = 1` is not needed. -/
theorem theoremA (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (heven : Even (orderOf (a * c))) (k l d J : ℕ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hl : l * k = orderOf (a * c)) (hd : (nbrs a (Subgroup.closure {b, c})).ncard = d)
    (hJ : (faceNbrs a c (Subgroup.closure {b, c})).ncard = J)
    (hd18 : 18 ≤ d) (hl4 : 4 ≤ l) (hld : 2 * l ≤ d) (hJd : 15 * J + 8 < 4 * d) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_both a b c ha hb hc hab hac hbc hgen h3 heven k l hk hl fun Z hZ H _ _ hZl =>
    ⟨exists_off (a := a) (by omega), fun hv => ?_, fun hv => ?_⟩
  · exact FaceAny.forest_all H (by omega) hv (by omega) (Or.inl (by omega)) (by omega)
  · exact face_forest_two H hZ hv (by omega) (by omega) (by omega) (by omega)

/-- **An even number of face points in `G`**, the last part of Theorem E (3) of `lovasz/FACE_CYCLES.md`. As in `theoremA`,
but `l` is even and `4 ≤ l ≤ d/2` is enough. -/
theorem hamilton_cycle_of_even_face (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (k l d : ℕ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hl : l * k = orderOf (a * c)) (hd : (nbrs a (Subgroup.closure {b, c})).ncard = d)
    (hl4 : 4 ≤ l) (hle : Even l) (hld : 2 * l ≤ d) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_both a b c ha hb hc hab hac hbc hgen h3 (hl ▸ hle.mul_right k) k l hk hl
    fun Z hZ H _ hv hZl => ⟨exists_off (a := a) (by omega), fun _ => ?_, fun ho => ?_⟩
  · exact FaceAll.forest H hv (hZl ▸ hle) (by omega) (by omega)
  · exact absurd (hv.add (hZl ▸ hle)) (Nat.not_even_iff_odd.2 ho)

/-- **Theorem C (2)** of `lovasz/FACE_CYCLES.md`, **for any number of cycles** (Theorem E (2)). A finite group `G` is
generated by distinct involutions `a, b, c` with `(ab)³ = 1`, and `|ac|` is even. The points are the cosets of
`D = ⟨b, c⟩`; `d ≥ 8` is the number of neighbours of a point, the point `D` has at most two neighbours on the face
`⟨a, c⟩`, and the face has `l = |ac|/k < d` points, `k` the order of `⟨ac⟩ ∩ ⟨bc⟩`. Let `N ≤ ⟨bc⟩` be a normal subgroup, for
example `N = K` or `N = 1`, and in `G/N` let `r = (bc)ʲ c` with `ara ∈ ⟨b, c⟩` and `gcd(j - 1, |bc|) ≤ 2`. Then the Cayley
graph of `G` has a Hamilton cycle. On the page `ν = 1`, so `N = N' = K`. -/
theorem theoremC2 (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (heven : Even (orderOf (a * c))) (k l d : ℕ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hl : l * k = orderOf (a * c)) (hd : (nbrs a (Subgroup.closure {b, c})).ncard = d)
    (hJ : (faceNbrs a c (Subgroup.closure {b, c})).ncard ≤ 2)
    (N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.zpowers (b * c))
    (j : ℤ) (hr : (a : G ⧸ N) * (((b : G ⧸ N) * c) ^ j * c) * a ∈ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})
    (hj : Int.gcd (j - 1) (orderOf ((b * c : G) : G ⧸ N)) ≤ 2) (hd8 : 8 ≤ d) (hld : l < d) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_both a b c ha hb hc hab hac hbc hgen h3 heven k l hk hl fun Z hZ H ⟨χ, xa, xb, xc⟩ _ hZl => ?_
  have I := invs_of_order ha hb hc hab hac hbc
  have T : Tri a b c := ⟨I.a2, I.b2, I.c2, braid_of_pow I h3, hgen⟩
  have hker : N ≤ χ.ker := fun x hx => Tri.rot_even xb xc (hN hx)
  have hND : N ≤ Subgroup.closure ({b, c} : Set G) := hN.trans (Subgroup.zpowers_le.2
    (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))))
  have F := fan_of (T.quot N) (χ := QuotientGroup.lift N χ hker) xa xb xc hr hj
  rw [← im_eq] at F
  have F : Fan a b (Subgroup.closure ({b, c} : Set G)) ((b * c) ^ j * c) := Fan.of_quot N hND I.a2 F
  refine ⟨exists_off (a := a) (by omega), fun hv => ?_, fun hv => ?_⟩
  · refine face_forest H F (by omega) hZ hv ?_
    have := Nat.mul_le_mul_left Z.card hJ
    omega
  · exact face_forest_two_fan H F (by omega) hZ hv hJ (by omega)

/-- **Theorem B (2)** of `lovasz/FACE_CYCLES.md`, **without an upper bound on the number of cycles** (Theorem E (3)). A
finite group `G` is generated by distinct involutions `a, b, c` with `(ab)³ = 1`, and `|ac|` is even. `K = ⟨ac⟩ ∩ ⟨bc⟩` has
`k` elements and `(bc)^(|bc|/k) = (ac)^u`. Let `N` be the largest normal subgroup of `G` in `⟨ac⟩`. In `G/N` let `l` be the
order of `ac`, let the points be the cosets of `⟨b, c⟩`, and let `d ≥ 12` be the number of neighbours of a point. Let `l`
and the number of points have different parity, and `l + 3 ≤ d/2`. The face `⟨a, c⟩` has `ν l = |ac|/k` points in `G`. If
`HasPath` holds in `G/N` and the face leaves `gcd(|ac|, u - 1) ≥ ν + 1` cycles, the Cayley graph of `G` has a Hamilton
cycle. (The page also has forests `F₀` other than the path with two edges. They need more points and more cycles.) -/
theorem theoremB (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (heven : Even (orderOf (a * c)))
    (u : ℤ) (k l d ν : ℕ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hu : (b * c) ^ (orderOf (b * c) / k) = (a * c) ^ u)
    (N : Subgroup G) [N.Normal] (hN : N = (Subgroup.zpowers (a * c)).normalCore)
    (hl : orderOf ((a * c : G) : G ⧸ N) = l) (hν : ν * l * k = orderOf (a * c))
    (hd : (nbrs (a : G ⧸ N) (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})).ncard = d)
    (hv : Odd (Nat.card ((G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}) + l))
    (hd12 : 12 ≤ d) (hld : 2 * (l + 3) ≤ d)
    (hP : HasPath (a : G ⧸ N) (b : G ⧸ N) (c : G ⧸ N) (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}))
    (hg : ν + 1 ≤ Int.gcd (orderOf (a * c)) (u - 1)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hKn := normal_K hgen (invs_of_order ha hb hc hab hac hbc)
  refine hamilton_cycle_of_above a b c ha hb hc hab hac hbc hgen h3 N (hN ▸ Subgroup.normalCore_le _)
    (hN ▸ Subgroup.normal_le_normalCore.2 inf_le_left) u k l hk hu hl
    (notMem_of_degree (by omega)) fun Z hZ hZc HQ H hK _ hve hZa hpar => ?_
  have hpar := hpar heven
  rw [← im_eq] at hd hv hP
  obtain ⟨x, y, x', hyx, hyx', hxx, hoff, ⟨g₁, h1, h2, e₁, he₁, h4⟩, g₂, h5, h6, e₂, he₂, h8⟩ := hP
  have hx : x ∉ Z := fun h => hoff x (by simp) ((hZ x).1 h)
  have hy : y ∉ Z := fun h => hoff y (by simp) ((hZ y).1 h)
  have hx' : x' ∉ Z := fun h => hoff x' (by simp) ((hZ x').1 h)
  have hc3 : (Z ∪ {x, y, x'}).card = Z.card + 3 := by
    rw [card_union_of_disjoint, card_eq_three.2 ⟨x, y, x', hyx.symm, hxx, hyx', rfl⟩]
    rw [disjoint_left]
    intro p hp h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> contradiction
  have hl0 : 0 < l := hl ▸ orderOf_pos _
  have hk0 : 0 < k := hk ▸ Nat.card_pos
  obtain ⟨S, hS, hSc⟩ := FaceAny.forest_all HQ (Z := Z ∪ {x, y, x'}) (by omega)
    (by rw [hc3, hZc, Nat.even_iff]; rw [Nat.odd_iff] at hv; omega) (by omega) (Or.inl (by omega)) (by omega)
  have hP := perfect_path H N hK hyx hyx' hxx hx hy hx' ⟨g₁, h1, h2, _, (hZ _).2 ⟨e₁, he₁, rfl⟩, h4⟩
    ⟨g₂, h5, h6, _, (hZ _).2 ⟨e₂, he₂, rfl⟩, h8⟩ hS hSc
  have hcab : (FaceOverlap.above N Z).card = (reps N (Subgroup.closure ({b, c} : Set G))).card * Z.card := card_above N hK Z
  have hνr : (reps N (Subgroup.closure ({b, c} : Set G))).card = ν := by
    refine Nat.eq_of_mul_eq_mul_right hl0 (Nat.eq_of_mul_eq_mul_right hk0 ?_)
    rw [hν, ← hZa, hcab, hZc]
  rw [hνr] at hP hcab
  refine ⟨⟨x, hx⟩, 1 + ν, by omega, by omega, ?_, hP⟩
  -- parity
  obtain ⟨T, -, hTc⟩ := lift (a := a) (b := b) N hK ⟨x, by simp⟩ hS hSc
  rw [card_above N hK, hνr, hc3] at hTc
  rw [← hTc, mul_add, Nat.even_iff] at hve
  rw [hcab, Nat.even_iff] at hpar
  rw [Nat.even_iff]
  omega

end statements
end FaceCycles

#print axioms FaceCycles.hamilton_cycle_of_quotient_all
#print axioms FaceCycles.hamilton_cycle_of_reflection_all
#print axioms FaceCycles.theorem8_all
#print axioms FaceCycles.theoremA
#print axioms FaceCycles.hamilton_cycle_of_even_face
#print axioms FaceCycles.theoremC2
#print axioms FaceCycles.theoremB
