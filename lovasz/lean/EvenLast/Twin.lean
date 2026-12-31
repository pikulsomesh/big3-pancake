import ReflDense.Bags
import ReflDenseEven.Choice

/-! A tree of untouched hexagons on the cycles of the closed curve, with one hexagon that has two points
of the same kind, both on no band or both on a band, whose cycles no other hexagon of the tree meets. -/

namespace EvenLast

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_h0 exists_choice2 exists_red
  tree_of_red
open ReflDense hiding exists_cho3
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- Of the three points of a hexagon two are of the same kind; they are taken as `eaD` and `ebaD`. -/
lemma pick_base (H : Pts a b c D) {C B : G ⧸ D → Prop} {N : G ⧸ D → G ⧸ D → Prop}
    (sy : ∀ p q, N p q → N q p) {e : G} (c0 : C (e : G ⧸ D)) (c1 : ∀ s, C (nb a b e s : G))
    (n0 : ∀ s, N (e : G ⧸ D) (nb a b e s : G))
    (n1 : N (nb a b e false : G) (nb a b e true : G)) :
    ∃ e₁ : G, C (e₁ : G ⧸ D) ∧ (∀ s, C (nb a b e₁ s : G)) ∧ (∀ s, N (e₁ : G ⧸ D) (nb a b e₁ s : G)) ∧
      N (nb a b e₁ false : G) (nb a b e₁ true : G) ∧
      (B (nb a b e₁ false : G) ↔ B (nb a b e₁ true : G)) := by
  have p1 : ((nb a b (e * a) false : G) : G ⧸ D) = e := by
    change ((e * a * a : G) : G ⧸ D) = e; rw [H.aa]
  have p2 : ((nb a b (e * a) true : G) : G ⧸ D) = (nb a b e true : G) := by
    change ((e * a * b * a : G) : G ⧸ D) = (e * b * a : G); rw [H.aba, H.pb]
  have q1 : ((nb a b (e * b * a) false : G) : G ⧸ D) = e := by
    change ((e * b * a * a : G) : G ⧸ D) = e; rw [H.aa, H.pb]
  have q2 : ((nb a b (e * b * a) true : G) : G ⧸ D) = (nb a b e false : G) := by
    change ((e * b * a * b * a : G) : G ⧸ D) = (e * a : G); rw [← H.aba, H.aa, H.pb]
  by_cases h : B (nb a b e false : G) ↔ B (nb a b e true : G)
  · exact ⟨e, c0, c1, n0, n1, h⟩
  by_cases h' : B (e : G ⧸ D) ↔ B (nb a b e true : G)
  · refine ⟨e * a, c1 false, ?_, ?_, ?_, ?_⟩
    · rintro (_ | _)
      exacts [by rw [p1]; exact c0, by rw [p2]; exact c1 true]
    · rintro (_ | _)
      exacts [by rw [p1]; exact sy _ _ (n0 false), by rw [p2]; exact n1]
    · rw [p1, p2]; exact n0 true
    · rw [p1, p2]; exact h'
  · refine ⟨e * b * a, c1 true, ?_, ?_, ?_, ?_⟩
    · rintro (_ | _)
      exacts [by rw [q1]; exact c0, by rw [q2]; exact c1 false]
    · rintro (_ | _)
      exacts [by rw [q1]; exact sy _ _ (n0 true), by rw [q2]; exact sy _ _ n1]
    · rw [q1, q2]; exact n0 false
    · rw [q1, q2]; tauto

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H I xa xb xc E R

/-- Points on the cycle of a clean point. -/
lemma sm_clean {p q : G ⧸ D} (hq : ¬ Dirty a b c D g i neg q) (h : Sm a b c D g i p q) :
    ¬ Dirty a b c D g i neg p := by
  rcases h with rfl | h
  exacts [hq, clean_band H xb xc E R h.symm hq]

/-- The clean points on the cycle of a point. -/
lemma card_sm' [Finite G] (p : G ⧸ D) :
    {q | ¬ Dirty a b c D g i neg q ∧ Sm a b c D g i p q}.ncard ≤ 2 := by
  by_cases hp : Dirty a b c D g i neg p
  · have : {q | ¬ Dirty a b c D g i neg q ∧ Sm a b c D g i p q} = ∅ :=
      Set.eq_empty_of_forall_notMem fun q hq => sm_clean H I xa xb xc E R hq.1 hq.2 hp
    rw [this, Set.ncard_empty]; omega
  · exact (Set.ncard_le_ncard (fun q hq => hq.2) (Set.toFinite _)).trans (card_sm H xb xc E R hp)

/-- **The tree on the cycles**, as `ReflDense.tree_of_red_col`; its hexagons outside `E₀` avoid the cycles in `Rm`. -/
theorem tree_of_red [Fintype G] {E₀ : Finset G} {Rm : Set (Cyl a b c g i neg)}
    (K : Red a b c D g i neg E₀ Rm) {L T M N : ℕ} (hL : ColCommon a D L)
    (hM : {p | Av a b c D g i neg Rm p}.ncard ≤ M)
    (hT : ∀ v : G, ¬ Av a b c D g i neg Rm (v : G ⧸ D) → (Nn a b c D g i v).card ≤ T)
    (hN : 2 * M + 2 + T ≤ N) (hLN : L ≤ N) (hm : 10 ^ 30 * N ≤ orderOf (c * b))
    (hD : Nat.card D = 2 * orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, E₀ ⊆ S ∧ (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, e ∈ E₀ ∨ ∀ x ∈ hexagon a b e, ¬ Av a b c D g i neg Rm (x : G ⧸ D) := by
  have hodd := odd_cycles H I xa xb xc E R hv
  let W : Type u := {z : Cyl a b c g i neg // z ∉ Rm}
  have hW : Nat.card W + 2 * E₀.card = Nat.card (Cyl a b c g i neg) := by
    rw [← K.card, add_comm]
    have := Set.ncard_add_ncard_compl Rm
    rwa [← Nat.card_coe_set_eq Rmᶜ] at this
  have hWodd : Odd (Nat.card W) := by
    obtain ⟨n, hn⟩ := hodd
    exact ⟨n - E₀.card, by omega⟩
  have hWne : Nonempty W := by
    by_contra h
    have : IsEmpty W := not_nonempty_iff.1 h
    rw [Nat.card_of_isEmpty] at hWodd
    exact absurd hWodd (by decide)
  obtain ⟨w₀⟩ := hWne
  let bag : G ⧸ D → W := fun p => if h : cy a b c D g i neg p ∉ Rm then ⟨_, h⟩ else w₀
  let X₀ : Finset (G ⧸ D) := (Set.toFinite {p | Av a b c D g i neg Rm p}).toFinset
  have hX : ∀ p, p ∉ X₀ ↔ ¬ Dirty a b c D g i neg p ∧ cy a b c D g i neg p ∉ Rm := fun p => by
    simp only [X₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Av, not_or]
  have hbag : ∀ p, p ∉ X₀ → (bag p).1 = cy a b c D g i neg p := fun p hp => by
    simp only [bag]; rw [dite_eq_left ((hX p).1 hp).2]
  have hsm : ∀ p q, p ∉ X₀ → q ∉ X₀ → bag p = bag q → Sm a b c D g i p q := fun p q hp hq h => by
    have := congrArg Subtype.val h
    rw [hbag p hp, hbag q hq] at this
    exact (cy_iff H I xa xb xc E R ((hX p).1 hp).1 ((hX q).1 hq).1).1 this
  have hXc : X₀.card ≤ M := by
    rwa [Set.ncard_eq_toFinset_card {p | Av a b c D g i neg Rm p}] at hM
  have : Fintype W := Fintype.ofFinite _
  obtain ⟨S, s1, s2, s3⟩ := tree_col H xb xc E R (V := W) (X₀ := X₀) (bag := bag) (fun w => by
      obtain ⟨p, h1, h2⟩ := exists_clean H I xa xb xc E R fun h => w.2 (K.spc _ h)
      have h3 : p ∉ X₀ := (hX p).2 ⟨h1, by rw [h2]; exact w.2⟩
      exact ⟨p, h3, Subtype.ext (by rw [hbag p h3, h2])⟩)
    (fun k => by
      by_contra h; exact ((hX _).1 h).1 (dirtyP k)) hsm
    (fun p q q' hp h h' => clean_uniq H xb xc E R ((hX p).1 hp).1 h h') hL hXc
    (fun v hv => hT v fun h => ((hX _).1 hv).2 (h.resolve_left ((hX _).1 hv).1)) hN hLN hm hD
    (by rwa [← Nat.card_eq_fintype_card])
  have hcl : ∀ e ∈ S, ∀ x : G, hx a b x = hx a b e → (x : G ⧸ D) ∉ X₀ := fun e he x hx' =>
    s1 e he _ ((mem_tri_hx H).2 ⟨x, hx', rfl⟩)
  refine ⟨E₀ ∪ S, Finset.subset_union_left, fun e he => ?_, fun Q hQ => ?_, ?_, fun e he => ?_⟩
  · rcases Finset.mem_union.1 he with he | he
    · exact K.free e he
    · refine untouched_of H R fun k hk => ?_
      obtain ⟨y, h1, h2⟩ := hk
      have := (hX _).1 (hcl e he y h1)
      rw [h2] at this
      exact this.1 (dirtyP k)
  · have key : ∀ e ∈ S, ∀ x : G, hx a b x = hx a b e → (bag (x : G ⧸ D)).1 = cyl a b c g i neg x :=
      fun e he x hx' => by
        have := hcl e he x hx'
        rw [hbag _ this, cy_eq H I xa xb xc E R ((hX _).1 this).1]
    have j1 := s2 (Q.comap Subtype.val) (fun e he => by
      have h1 := hQ e (Finset.mem_union_right _ he)
      rw [← key e he e rfl, ← key e he (e * a) (hx_a H e),
        ← key e he (e * b * a) (by rw [hx_a H, hx_b H])] at h1
      exact h1)
    have j2 : ∀ z : Cyl a b c g i neg, ∃ w, w ∉ Rm ∧ Q z w := fun z => by
      by_cases hz : z ∈ Rm
      · exact K.join Q (fun e he => hQ e (Finset.mem_union_left _ he)) z hz
      · exact ⟨z, hz, Q.refl z⟩
    intro x y
    obtain ⟨x', h1, h2⟩ := j2 x
    obtain ⟨y', h3, h4⟩ := j2 y
    exact Q.trans h2 (Q.trans (j1 ⟨x', h1⟩ ⟨y', h3⟩) (Q.symm h4))
  · have := Finset.card_union_le E₀ S
    omega
  · refine (Finset.mem_union.1 he).imp id fun he x hx' h => ?_
    have h1 := (hX _).1 (hcl e he x ((hx_iff H).1 hx'))
    exact h.elim h1.1 h1.2

/-- **One more hexagon**, with two points of the same kind on cycles that no hexagon of `E₀` meets;
the third point is on a cycle that stays. -/
lemma extend_twin [Fintype G] {E₀ : Finset G} {Rm : Set (Cyl a b c g i neg)}
    (K : Red a b c D g i neg E₀ Rm) {M L : ℕ} (hL : ColCommon a D L)
    (hM : {p | Av a b c D g i neg Rm p}.ncard ≤ M) (hm : 200 * (M + L + 100) < orderOf (c * b)) :
    ∃ (e₁ : G) (R₁ : Set (Cyl a b c g i neg)), Red a b c D g i neg (insert e₁ E₀) R₁ ∧
      {p | Av a b c D g i neg R₁ p}.ncard ≤ M + 4 ∧ (∀ z ∈ Rm, z ∈ R₁) ∧
      ¬ Dirty a b c D g i neg (e₁ : G ⧸ D) ∧ (∀ s, ¬ Dirty a b c D g i neg (nb a b e₁ s : G)) ∧
      (∀ s, cyl a b c g i neg (nb a b e₁ s) ∈ R₁) ∧
      (∀ s, ¬ Sm a b c D g i (e₁ : G ⧸ D) (nb a b e₁ s : G)) ∧
      ¬ Sm a b c D g i (nb a b e₁ false : G) (nb a b e₁ true : G) ∧
      ((∃ q, Bd a b c D g i (nb a b e₁ false : G) q) ↔ ∃ q, Bd a b c D g i (nb a b e₁ true : G) q) ∧
      ∀ e ∈ E₀, ∀ x ∈ hexagon a b e, ∀ s, ¬ Sm a b c D g i (x : G ⧸ D) (nb a b e₁ s : G) := by
  -- the number of hexagons
  have cE : 2 * E₀.card ≤ 17 + 12 * L + M := by
    rw [← K.card]
    have h : Rm ⊆ {z | Spc a b c D g i neg z} ∪ cy a b c D g i neg '' {p | Av a b c D g i neg Rm p} := by
      intro z hz
      by_cases h : Spc a b c D g i neg z
      · exact Or.inl h
      · obtain ⟨p, h1, h2⟩ := exists_clean H I xa xb xc E R h
        exact Or.inr ⟨p, Or.inr (by rw [h2]; exact hz), h2⟩
    have h1 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h2 := Set.ncard_image_le (f := cy a b c D g i neg) (Set.toFinite {p | Av a b c D g i neg Rm p})
    have h3 := card_spc H I xa xb xc E R hL
    have h4 : {z | Spc a b c D g i neg z}.ncard = Nat.card {z // Spc a b c D g i neg z} :=
      (Nat.card_coe_set_eq _).symm
    omega
  -- the points that are avoided
  let leg : Fin 3 → G → G := fun t e => if t = 0 then e else if t = 1 then e * a else e * b * a
  let Y : Set (G ⧸ D) := ⋃ t : E₀ × Fin 3, {q | ¬ Dirty a b c D g i neg q ∧
    Sm a b c D g i (leg t.2 t.1 : G) q}
  have cY : Y.ncard ≤ 6 * E₀.card := by
    have := ncard_iUnion_le' (n := 2) (s := fun t : E₀ × Fin 3 => {q | ¬ Dirty a b c D g i neg q ∧
      Sm a b c D g i (leg t.2 t.1 : G) q}) fun t => card_sm' H I xa xb xc E R _
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at this
    exact this.trans (by omega)
  let X : Set (G ⧸ D) := {q | Av a b c D g i neg Rm q} ∪ Y
  have cX : X.ncard ≤ M + 6 * E₀.card :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add hM cY)
  -- a first point
  obtain ⟨j₀, -, f₀⟩ := pick2 (a := a) (D := D) H xb xc E (u := g 0)
    (N := Finset.range (orderOf (c * b))) (fun j hj => Finset.mem_range.1 hj) X
    (by rw [Finset.card_range]; omega)
  obtain ⟨v, hv⟩ : ∃ v, v = nb a b (g 0 * (c * b) ^ j₀) true := ⟨_, rfl⟩
  have vX : (v : G ⧸ D) ∉ X := by rw [hv]; exact f₀ true
  have cl : ∀ {q : G ⧸ D}, q ∉ X → ¬ Dirty a b c D g i neg q := fun h h' => h (Or.inl (Or.inl h'))
  have nP : ∀ k, (g k : G ⧸ D) ≠ v := fun k h => cl vX (by rw [← h]; exact dirtyP k)
  have hhalf := half H xa xb xc E R nP
  let X' : Set (G ⧸ D) := X ∪ {q | Sm a b c D g i (v : G ⧸ D) q}
  have cX' : X'.ncard ≤ M + 6 * E₀.card + 2 :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add cX (card_sm H xb xc E R (cl vX)))
  obtain ⟨j, hj, f⟩ := pick2 (a := a) (D := D) H xb xc E (u := v)
    (N := Finset.range (orderOf (c * b)) \ Nn a b c D g i v)
    (fun j hj => Finset.mem_range.1 (Finset.mem_sdiff.1 hj).1) X' (by
      have h1 := Finset.le_card_sdiff (Nn a b c D g i v) (Finset.range (orderOf (c * b)))
      rw [Finset.card_range] at h1
      omega)
  obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.1 hj
  have ev : ((v * (c * b) ^ j : G) : G ⧸ D) = v := p_pow H _ _
  obtain ⟨e₁, c0, c1, n0, n1, hk⟩ := pick_base (a := a) (b := b) (c := c) (D := D) H
    (C := fun q => q ∉ X) (B := fun p => ∃ q, Bd a b c D g i p q)
    (N := fun p q => ¬ Sm a b c D g i p q) (fun p q h h' => h h'.symm) (e := v * (c * b) ^ j)
    (by beta_reduce; rw [ev]; exact vX) (fun s h => f s (Or.inl h))
    (fun s h => f s (Or.inr (by rw [ev] at h; exact h))) (fun h => by
      rcases h with h | h
      · exact nb_ne' H _ true h
      · exact hj2 (Finset.mem_filter.2 ⟨hj1, h⟩))
  have re : ∀ {x y : G}, ¬ Dirty a b c D g i neg (x : G ⧸ D) → ¬ Dirty a b c D g i neg (y : G ⧸ D) →
      cyl a b c g i neg x = cyl a b c g i neg y → Sm a b c D g i (x : G ⧸ D) (y : G ⧸ D) :=
    fun hx' hy h => (reach_iff H I xa xb xc E R hx' hy).1 (cyl_eq.1 h)
  have nr : ∀ x : G, (x : G ⧸ D) ∉ X → cyl a b c g i neg x ∉ Rm := fun x hx' h => hx' (Or.inl (Or.inr (by
    rw [cy_eq H I xa xb xc E R (cl hx')]; exact h)))
  let R₁ := insert (cyl a b c g i neg (nb a b e₁ false)) (insert (cyl a b c g i neg (nb a b e₁ true)) Rm)
  have hE : ∀ e ∈ E₀, ∀ x ∈ hexagon a b e, ∀ s, ¬ Sm a b c D g i (x : G ⧸ D) (nb a b e₁ s : G) := by
    intro e he x hx' s h
    refine c1 s (Or.inr ?_)
    have key : ∀ t : Fin 3, (x : G ⧸ D) = (leg t e : G) → ((nb a b e₁ s : G) : G ⧸ D) ∈ Y := fun t ht =>
      Set.mem_iUnion.2 ⟨(⟨e, he⟩, t), cl (c1 s), by rw [← ht]; exact h⟩
    rw [mem_hexagon] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact key 0 rfl
    · exact key 0 (H.pb _)
    · exact key 1 rfl
    · exact key 1 (H.pb _)
    · exact key 2 rfl
    · exact key 2 (H.pb _)
  have e1E : e₁ ∉ E₀ := fun h => hE e₁ h (nb a b e₁ false)
    (mem_hexagon.2 (by simp [nb])) false (Or.inl rfl)
  have hw : cyl a b c g i neg e₁ ∉ R₁ := by
    rintro (h | h | h)
    exacts [n0 _ (re (cl c0) (cl (c1 _)) h), n0 _ (re (cl c0) (cl (c1 _)) h), nr _ c0 h]
  refine ⟨e₁, R₁, ⟨?_, fun z hz => Or.inr (Or.inr (K.spc z hz)), ?_, ?_⟩, ?_,
    fun z hz => Or.inr (Or.inr hz), cl c0, fun s => cl (c1 s), ?_, n0, n1, hk, hE⟩
  · rw [Finset.card_insert_of_notMem e1E, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem (nr _ (c1 _)),
      K.card]
    · ring
    · rintro (h | h)
      exacts [n1 (re (cl (c1 _)) (cl (c1 _)) h), nr _ (c1 _) h]
  · intro x hx'
    rcases Finset.mem_insert.1 hx' with rfl | hx'
    · refine untouched_of H R fun k hk => ?_
      obtain ⟨s, hs⟩ := on_nb H hk (fun h => cl c0 (by rw [← h]; exact dirtyP k))
      exact cl (c1 s) (by rw [← hs]; exact dirtyP k)
    · exact K.free x hx'
  · intro Q hQ
    have q := hQ e₁ (Finset.mem_insert_self _ _)
    rintro z (rfl | rfl | hz)
    · exact ⟨_, hw, Q.symm q.1⟩
    · exact ⟨_, hw, Q.symm q.2⟩
    · obtain ⟨w, h1, h2⟩ := K.join Q (fun e he => hQ e (Finset.mem_insert_of_mem he)) z hz
      by_cases h3 : w = cyl a b c g i neg (nb a b e₁ false)
      · subst h3; exact ⟨_, hw, Q.trans h2 (Q.symm q.1)⟩
      by_cases h4 : w = cyl a b c g i neg (nb a b e₁ true)
      · subst h4; exact ⟨_, hw, Q.trans h2 (Q.symm q.2)⟩
      refine ⟨w, ?_, h2⟩
      rintro (h | h | h)
      exacts [h3 h, h4 h, h1 h]
  · have h : {q | Av a b c D g i neg R₁ q} ⊆ {q | Av a b c D g i neg Rm q} ∪
        ({q | Sm a b c D g i (nb a b e₁ false : G) q} ∪ {q | Sm a b c D g i (nb a b e₁ true : G) q}) := by
      rintro q hq
      by_cases hd : Dirty a b c D g i neg q
      · exact Or.inl (Or.inl hd)
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rcases hq.resolve_left hd with h | h | h
      · rw [cy_eq H I xa xb xc E R hd] at h
        exact Or.inr (Or.inl (re (cl (c1 _)) hd h.symm))
      · rw [cy_eq H I xa xb xc E R hd] at h
        exact Or.inr (Or.inr (re (cl (c1 _)) hd h.symm))
      · exact Or.inl (Or.inr h)
    have h1 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h2 := Set.ncard_union_le {q | Sm a b c D g i (nb a b e₁ false : G) q}
      {q | Sm a b c D g i (nb a b e₁ true : G) q}
    have h3 := card_sm H xb xc E R (cl (c1 false))
    have h4 := card_sm H xb xc E R (cl (c1 true))
    omega
  · rintro (_ | _)
    exacts [Or.inl rfl, Or.inr (Or.inl rfl)]

/-- **The tree with twins.** -/
theorem exists_twin_tree [Fintype G] (hv : Even (Nat.card (G ⧸ D))) (hD : Nat.card D = 2 * orderOf (c * b))
    {L : ℕ} (hL : ColCommon a D L) (hm0 : 10 ^ 64 ≤ orderOf (c * b))
    (hm : 10 ^ 35 * L ≤ orderOf (c * b)) :
    ∃ (S : Finset G) (e₁ : G), e₁ ∈ S ∧ (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ¬ Dirty a b c D g i neg (e₁ : G ⧸ D) ∧ (∀ s, ¬ Dirty a b c D g i neg (nb a b e₁ s : G)) ∧
      (∀ s, ¬ Sm a b c D g i (e₁ : G ⧸ D) (nb a b e₁ s : G)) ∧
      ¬ Sm a b c D g i (nb a b e₁ false : G) (nb a b e₁ true : G) ∧
      ((∃ q, Bd a b c D g i (nb a b e₁ false : G) q) ↔ ∃ q, Bd a b c D g i (nb a b e₁ true : G) q) ∧
      ∀ e ∈ S, e ≠ e₁ → ∀ x ∈ hexagon a b e, ∀ s, ¬ Sm a b c D g i (x : G ⧸ D) (nb a b e₁ s : G) := by
  obtain ⟨E₀, Rm₀, K₀, hin, hM₀⟩ := ReflDenseEven.exists_red H I xa xb xc E R hL (by omega)
  let T := orderOf (c * b) / 10 ^ 32 + 1
  have hT := Nat.lt_div_mul_add (a := orderOf (c * b)) (show 0 < 10 ^ 32 by norm_num)
  have hT' := Nat.div_mul_le_self (orderOf (c * b)) (10 ^ 32)
  let Ex := Finset.univ.filter fun p : G ⧸ D => T ≤
    (Lk a b c r D g i 0 p).card + (Lk a b c r D g i 1 p).card
  have hEx : Ex.card ≤ 10 ^ 32 := by
    by_contra hcon
    push Not at hcon
    have h1 : Ex.card * T ≤ orderOf (c * b) := few_over H R T
    have h2 := Nat.mul_le_mul_right T hcon.le
    simp only [T] at h1 h2
    omega
  obtain ⟨E₁, Rm, -, K, -, hEa, hM₁⟩ := extend H I xa xb xc E R K₀ hin Ex (by omega)
  obtain ⟨e₁, R₁, K₁, hM₂, hsub, d0, d1, hR, n0, n1, hk, hE⟩ := extend_twin H I xa xb xc E R K hL
    (M := 38 + 27 * L + 4 * 10 ^ 32) (by omega) (by omega)
  obtain ⟨S, h0, h1, h2, h3, h4⟩ := tree_of_red H I xa xb xc E R K₁ hL (T := T)
    (M := 42 + 27 * L + 4 * 10 ^ 32) (N := 2 * (42 + 27 * L + 4 * 10 ^ 32) + 2 + T) (by omega)
    (fun v hv => by
      have h1 := card_Nn H xb xc E R (v := v) fun k h => hv (Or.inl (by rw [← h]; exact dirtyP k))
      have h2 : ¬ T ≤ _ := fun h => hv ((hEa _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)).imp id (hsub _))
      omega) le_rfl (by omega) (by simp only [T]; omega) hD hv
  refine ⟨S, e₁, h0 (Finset.mem_insert_self _ _), h1, h2, h3, d0, d1, n0, n1, hk, fun e he hne x hx' s h => ?_⟩
  rcases h4 e he with h5 | h5
  · exact hE e ((Finset.mem_insert.1 h5).resolve_left hne) x hx' s h
  · have h6 := h5 x hx'
    have h7 := sm_clean H I xa xb xc E R (d1 s) h
    refine h6 (Or.inr ?_)
    rw [(cy_iff H I xa xb xc E R h7 (d1 s)).2 h, cy_eq H I xa xb xc E R (d1 s)]
    exact hR s

end

end EvenLast
