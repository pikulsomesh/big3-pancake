import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! The connectivity of a strongly connected arc-transitive digraph is its degree (Hamidoune).
Proof with smallest fragments: their translates are equal or disjoint, so a smallest fragment that
contains an arc contains everything that can be reached from it. -/

namespace Tutte

open Finset
open Classical

variable {V : Type*} [Fintype V]

/-- the points outside `N` that can be reached from `N` by one arc -/
noncomputable def bdry (E : V → V → Prop) (N : Finset V) : Finset V :=
  univ.filter fun y => y ∉ N ∧ ∃ x ∈ N, E x y

lemma mem_bdry {E : V → V → Prop} {N : Finset V} {y : V} : y ∈ bdry E N ↔ y ∉ N ∧ ∃ x ∈ N, E x y := by
  unfold bdry; simp only [mem_filter, mem_univ, true_and]

/-- the points neither in `N` nor in its boundary -/
noncomputable def far (E : V → V → Prop) (N : Finset V) : Finset V := (N ∪ bdry E N)ᶜ

lemma mem_far {E : V → V → Prop} {N : Finset V} {y : V} : y ∈ far E N ↔ y ∉ N ∧ ∀ x ∈ N, ¬ E x y := by
  unfold far; rw [mem_compl, mem_union, mem_bdry]
  constructor
  · intro h; push Not at h; exact ⟨h.1, fun x hx => h.2 h.1 x hx⟩
  · rintro ⟨h1, h2⟩ (h | ⟨-, x, hx, h⟩); exacts [h1 h, h2 x hx h]

lemma card_split (E : V → V → Prop) (N : Finset V) :
    N.card + (bdry E N).card + (far E N).card = Fintype.card V := by
  unfold far
  rw [← card_union_of_disjoint, card_add_card_compl]
  rw [disjoint_left]; exact fun x hx h => (mem_bdry.1 h).1 hx

/-- the reversed digraph -/
def rev (E : V → V → Prop) (x y : V) : Prop := E y x

lemma bdry_far (E : V → V → Prop) (N : Finset V) : bdry (rev E) (far E N) ⊆ bdry E N := by
  intro y hy
  obtain ⟨h1, x, hx, h2⟩ := mem_bdry.1 hy
  have h3 := (mem_far.1 hx).2
  have h4 : y ∉ N := fun h => h3 y h h2
  rw [mem_bdry]
  refine ⟨h4, ?_⟩
  by_contra h
  push Not at h
  exact h1 (mem_far.2 ⟨h4, h⟩)

lemma bdry_submod (E : V → V → Prop) (A B : Finset V) :
    (bdry E (A ∩ B)).card + (bdry E (A ∪ B)).card ≤ (bdry E A).card + (bdry E B).card := by
  rw [← card_union_add_card_inter (bdry E A), ← card_union_add_card_inter (bdry E (A ∩ B))]
  refine Nat.add_le_add (card_le_card fun y => ?_) (card_le_card fun y => ?_) <;>
    simp only [mem_union, mem_inter, mem_bdry]
  · rintro (⟨h1, x, hx, h2⟩ | ⟨h1, x, hx, h2⟩)
    · by_cases h : y ∈ A
      · exact Or.inr ⟨fun h' => h1 ⟨h, h'⟩, x, hx.2, h2⟩
      · exact Or.inl ⟨h, x, hx.1, h2⟩
    · rcases hx with hx | hx
      · exact Or.inl ⟨fun h => h1 (Or.inl h), x, hx, h2⟩
      · exact Or.inr ⟨fun h => h1 (Or.inr h), x, hx, h2⟩
  · rintro ⟨⟨-, x, hx, h2⟩, h1, -⟩
    exact ⟨⟨fun h => h1 (Or.inl h), x, hx.1, h2⟩, fun h => h1 (Or.inr h), x, hx.2, h2⟩

variable {G : Type*} [Group G] [MulAction G V]

/-- a digraph of degree `d` on which `G` acts transitively on the arcs, and in which every proper
nonempty set has an arc out -/
structure ArcTr (G : Type*) [Group G] {V : Type*} [Fintype V] [MulAction G V] (E : V → V → Prop) (d : ℕ) :
    Prop where
  inv : ∀ (g : G) x y, E x y → E (g • x) (g • y)
  tr : ∀ x y x' y', E x y → E x' y' → ∃ g : G, g • x = x' ∧ g • y = y'
  out : ∀ x, (univ.filter fun y => E x y).card = d
  inn : ∀ x, (univ.filter fun y => E y x).card = d
  irr : ∀ x, ¬ E x x
  conn : ∀ N : Finset V, N.Nonempty → N ≠ univ → (bdry E N).Nonempty

namespace ArcTr
variable {E : V → V → Prop} {d : ℕ}

lemma rev (H : ArcTr G E d) : ArcTr G (rev E) d where
  inv g x y h := H.inv g y x h
  tr x y x' y' h h' := by obtain ⟨g, h1, h2⟩ := H.tr y x y' x' h h'; exact ⟨g, h2, h1⟩
  out x := H.inn x
  inn x := H.out x
  irr x := H.irr x
  conn N h1 h2 := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h3 : Nᶜ.Nonempty := by
      rw [nonempty_iff_ne_empty]; intro h'; exact h2 (compl_eq_empty_iff N |>.1 h')
    obtain ⟨y, hy⟩ := H.conn Nᶜ h3 fun h' => by
      obtain ⟨x, hx⟩ := h1
      have := mem_univ x; rw [← h', mem_compl] at this; exact this hx
    obtain ⟨hy1, x, hx, hxy⟩ := mem_bdry.1 hy
    have : x ∈ bdry (Tutte.rev E) N := mem_bdry.2 ⟨mem_compl.1 hx, y, by simpa using hy1, hxy⟩
    rw [h] at this; exact notMem_empty _ this

lemma card_smul (H : ArcTr G E d) (g : G) (N : Finset V) :
    (bdry E (N.image fun x => g • x)).card = (bdry E N).card := by
  have hi : ∀ x, g • x ∈ N.image (fun x => g • x) ↔ x ∈ N := fun x => by
    simp [smul_left_cancel_iff]
  refine (card_bij (fun y _ => g • y) (fun y hy => ?_) (fun _ _ _ _ h => MulAction.injective g h) fun y hy => ?_).symm
  · obtain ⟨h1, x, hx, h2⟩ := mem_bdry.1 hy
    exact mem_bdry.2 ⟨by rwa [hi], g • x, mem_image_of_mem _ hx, H.inv g x y h2⟩
  · obtain ⟨h1, x, hx, h2⟩ := mem_bdry.1 hy
    obtain ⟨x, hx', rfl⟩ := mem_image.1 hx
    refine ⟨g⁻¹ • y, mem_bdry.2 ⟨?_, x, hx', ?_⟩, smul_inv_smul g y⟩
    · rw [← hi, smul_inv_smul]; exact h1
    · have := H.inv g⁻¹ _ _ h2; rwa [inv_smul_smul] at this

/-- a set with at least `r` points, and at least `r` points neither in it nor in its boundary -/
def Fr (E : V → V → Prop) (r : ℕ) (N : Finset V) : Prop := r ≤ N.card ∧ r ≤ (far E N).card

/-- Let `k` be the smallest boundary of a set with at least `r` points inside and `r` points far
away, and `A` a smallest such set with boundary `k`. A translate that meets `A` in at least `r` points
is equal to it. -/
lemma translate (H : ArcTr G E d) {r k : ℕ} (hr : 1 ≤ r) {A : Finset V} (hA : Fr E r A) (hk : (bdry E A).card = k)
    (hmin : ∀ N, Fr E r N → (bdry E N).card ≤ k → A.card ≤ N.card)
    (hsize : A.card ≤ (far E A).card)
    (hlow : ∀ N, Fr E r N → k ≤ (bdry E N).card)
    (g : G) (hg : r ≤ (A ∩ A.image fun x => g • x).card) : (A.image fun x => g • x) = A := by
  by_contra hne
  set B := A.image fun x => g • x with hB
  have hc : B.card = A.card := card_image_of_injective _ (MulAction.injective g)
  have hbk : (bdry E B).card = k := by rw [hB, H.card_smul, hk]
  have hlt : (A ∩ B).card < A.card := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h => hne ?_⟩)
    exact (eq_of_subset_of_card_le (inter_eq_left.1 h) hc.le).symm
  have hfar : far E A ⊆ far E (A ∩ B) := fun y hy => by
    rw [mem_far] at hy ⊢
    exact ⟨fun h => hy.1 (mem_inter.1 h).1, fun x hx => hy.2 x (mem_inter.1 hx).1⟩
  have h1 : k < (bdry E (A ∩ B)).card := by
    by_contra h
    exact absurd (hmin _ ⟨hg, hA.2.trans (card_le_card hfar)⟩ (not_lt.1 h)) (not_le.2 hlt)
  have h2 := bdry_submod E A B
  have h3 := card_union_add_card_inter A B
  have h4 := card_split E A
  have h5 := card_split E (A ∪ B)
  have h6 := hA.1
  have := hlow (A ∪ B) ⟨by omega, by omega⟩
  omega

/-- **The connectivity is the degree.** -/
theorem connectivity (H : ArcTr G E d) (N : Finset V) (h1 : N.Nonempty) (h2 : (far E N).Nonempty) :
    d ≤ (bdry E N).card := by
  by_contra hcon
  push Not at hcon
  -- smallest boundary, for both directions
  let P : ℕ → Prop := fun k => ∃ N, Fr E 1 N ∧ (bdry E N).card = k
  let P' : ℕ → Prop := fun k => ∃ N, Fr (Tutte.rev E) 1 N ∧ (bdry (Tutte.rev E) N).card = k
  have hex : ∃ k, P k ∨ P' k := ⟨_, Or.inl ⟨N, ⟨card_pos.2 h1, card_pos.2 h2⟩, rfl⟩⟩
  have key : ∀ (F : V → V → Prop), ArcTr G F d → ∀ k < d, (∀ N, Fr F 1 N → k ≤ (bdry F N).card) →
      ∀ A, Fr F 1 A → (bdry F A).card = k → (∀ N, Fr F 1 N → (bdry F N).card ≤ k → A.card ≤ N.card) →
      A.card ≤ (far F A).card → False := by
    intro F HF k hkd hk A hA hAk hmin hsize
    have tr := HF.translate le_rfl hA hAk hmin hsize hk
    obtain ⟨x, hx⟩ := card_pos.1 hA.1
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ A, F x y := by
      by_contra h
      push Not at h
      have : (univ.filter fun y => F x y) ⊆ bdry F A := fun y hy =>
        mem_bdry.2 ⟨fun h' => h y h' (mem_filter.1 hy).2, x, hx, (mem_filter.1 hy).2⟩
      have := card_le_card this
      rw [HF.out, hAk] at this; omega
    obtain ⟨v, hv⟩ := HF.conn A ⟨x, hx⟩ fun h => by
      obtain ⟨z, hz⟩ := card_pos.1 hA.2
      exact (mem_far.1 hz).1 (h ▸ mem_univ z)
    obtain ⟨hv, u, hu, huv⟩ := mem_bdry.1 hv
    obtain ⟨g, rfl, rfl⟩ := HF.tr x y u v hxy huv
    have := tr g (card_pos.2 ⟨g • x, mem_inter.2 ⟨hu, mem_image_of_mem _ hx⟩⟩)
    exact hv (this ▸ mem_image_of_mem _ hy)
  have hm := Nat.find_spec hex
  have hlow : ∀ j, P j ∨ P' j → Nat.find hex ≤ j := fun j h => Nat.find_min' hex h
  have hkd : Nat.find hex < d := (hlow _ (Or.inl ⟨N, ⟨card_pos.2 h1, card_pos.2 h2⟩, rfl⟩)).trans_lt hcon
  generalize Nat.find hex = k at hm hlow hkd
  have farrev : ∀ (F : V → V → Prop) (A : Finset V), Fr F 1 A → Fr (Tutte.rev F) 1 (far F A) := by
    intro F A hA
    refine ⟨hA.2, ?_⟩
    obtain ⟨x, hx⟩ := card_pos.1 hA.1
    exact card_pos.2 ⟨x, mem_far.2 ⟨fun h => (mem_far.1 h).1 hx, fun y hy h => (mem_far.1 hy).2 x hx h⟩⟩
  -- smallest sets, for both directions
  let S := univ.filter fun A : Finset V => (Fr E 1 A ∧ (bdry E A).card ≤ k) ∨
    (Fr (Tutte.rev E) 1 A ∧ (bdry (Tutte.rev E) A).card ≤ k)
  have hS : S.Nonempty := by
    rcases hm with ⟨A, h, h'⟩ | ⟨A, h, h'⟩
    · exact ⟨A, mem_filter.2 ⟨mem_univ _, Or.inl ⟨h, h'.le⟩⟩⟩
    · exact ⟨A, mem_filter.2 ⟨mem_univ _, Or.inr ⟨h, h'.le⟩⟩⟩
  obtain ⟨A, hA, hmin⟩ := exists_min_image S card hS
  rcases (mem_filter.1 hA).2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · refine key E H k hkd (fun N hN => hlow _ (Or.inl ⟨N, hN, rfl⟩)) A h3
      (le_antisymm h4 (hlow _ (Or.inl ⟨A, h3, rfl⟩))) (fun N hN h => hmin N (mem_filter.2 ⟨mem_univ _, Or.inl ⟨hN, h⟩⟩)) ?_
    exact hmin _ (mem_filter.2 ⟨mem_univ _, Or.inr ⟨farrev E A h3, (card_le_card (bdry_far E A)).trans h4⟩⟩)
  · refine key _ H.rev k hkd (fun N hN => hlow _ (Or.inr ⟨N, hN, rfl⟩)) A h3
      (le_antisymm h4 (hlow _ (Or.inr ⟨A, h3, rfl⟩))) (fun N hN h => hmin N (mem_filter.2 ⟨mem_univ _, Or.inr ⟨hN, h⟩⟩)) ?_
    exact hmin _ (mem_filter.2 ⟨mem_univ _, Or.inl ⟨farrev (Tutte.rev E) A h3, (card_le_card (bdry_far (Tutte.rev E) A)).trans h4⟩⟩)

end ArcTr

end Tutte
