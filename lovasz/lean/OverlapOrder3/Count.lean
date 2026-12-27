import OverlapOrder3.Cost

/-! The count over all classes excludes the subspace of `forced`, if all edges at a set `F` of seven
hexagons far from the walk are in `W`. -/

set_option linter.unusedSectionVars false

open Module Parity

namespace HexMap

universe u
variable {G : Type u} [Fintype G] [DecidableEq G]

/-- `A` is connected and contains `h`. -/
def Con (H : Zig G) (h : G) (A : Finset G) : Prop :=
  h ∈ A ∧ ∀ B : Finset G, TC H B → h ∈ B → (∀ g ∈ B, g ∈ A → H.α g ∈ A → H.α g ∈ B) → A ⊆ B

/-- What we need about the map near the seven hexagons `F`. -/
structure Good (H : Zig G) (h : G) (F : Finset G) : Prop where
  cuts : H.Cuts
  cut6 : H.Cut6
  conn : ∀ A : Finset G, TC H A → A ⊆ H.V → (cut H H.V A).card = 0 → A = ∅ ∨ A = H.V
  big : 180 < H.D.card
  cutV : ∀ A : Finset G, TC H A → A ⊆ H.V → (cut H H.V A).card ≤ 9 →
    A.card ≤ 4140 ∨ (H.V \ A).card ≤ 4140
  small : ∀ A : Finset G, TC H A → (cut H Finset.univ A).card ≤ 9 →
    A.card ≤ (cut H Finset.univ A).card * (2 * (cut H Finset.univ A).card + 2) ∨
    Aᶜ.card ≤ (cut H Finset.univ A).card * (2 * (cut H Finset.univ A).card + 2)
  tc : TC H F
  con : Con H h F
  card : F.card = 21
  cut9 : 9 ≤ (cut H Finset.univ F).card
  cut8 : ∀ y ∉ F, ∀ X : Finset G, (∀ g, g ∈ X ↔ H.hx g = H.hx y) →
    8 ≤ (cut H Finset.univ (F ∪ X)).card
  far : ∀ A : Finset G, TC H A → Con H h A → A.card ≤ 4374 → A ⊆ H.V

namespace Zig
variable (H : Zig G)
include H

/-- The hexagon of `y`. -/
def hex3 (y : G) : Finset G := {y, H.τ y, H.τ (H.τ y)}

lemma mem_hex3 {y g : G} : g ∈ H.hex3 y ↔ H.hx g = H.hx y := by
  rw [hex3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · rfl
    · exact H.hex_t _
    · rw [H.hex_t, H.hex_t]
  · exact fun e => H.hex_cases e

lemma hex3_card (y : G) : (H.hex3 y).card = 3 := by
  obtain ⟨n1, n2⟩ := H.gt_ne y
  exact Finset.card_eq_three.2 ⟨_, _, _, n1.symm, n2.symm, (H.t1 _).symm, rfl⟩

lemma hex3_TC (y : G) : TC H (H.hex3 y) := fun g hg => by
  rw [mem_hex3] at hg ⊢; rwa [H.hex_t]

lemma hex3_sub {y : G} {A : Finset G} (hA : TC H A) (hy : y ∈ A) : H.hex3 y ⊆ A := by
  intro g hg
  rw [hex3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl
  exacts [hy, hA _ hy, hA _ (hA _ hy)]

lemma hexUnion_card (S : Finset (Hex H)) : (hexUnion H S).card = 3 * S.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := H.hx) (t := S) (fun g hg => mem_hexUnion.1 hg),
    Finset.sum_congr rfl (g := fun _ => 3), Finset.sum_const, smul_eq_mul, mul_comm]
  intro q hq
  rw [← H.hex3_card q.out]
  congr 1; ext g
  rw [Finset.mem_filter, mem_hexUnion, mem_hex3, H.hx_out]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hq, h⟩⟩

variable {H} in
/-- A connected set and a neighbour hexagon. -/
lemma _root_.HexMap.Con.add {h : G} {A : Finset G} (hA : Con H h A) {R : Finset G}
    (hR : ∀ B : Finset G, TC H B → (∃ g ∈ A, g ∈ B ∧ H.α g ∈ R) → A ⊆ B →
      (∀ g ∈ B, g ∈ A ∪ R → H.α g ∈ A ∪ R → H.α g ∈ B) → R ⊆ B)
    (hg : ∃ g ∈ A, H.α g ∈ R) : Con H h (A ∪ R) := by
  refine ⟨Finset.mem_union_left _ hA.1, fun B hB hh hc => ?_⟩
  have h1 : A ⊆ B := hA.2 B hB hh fun g h1 h2 h3 =>
    hc g h1 (Finset.mem_union_left _ h2) (Finset.mem_union_left _ h3)
  obtain ⟨g, h2, h3⟩ := hg
  exact Finset.union_subset h1 (hR B hB ⟨g, h2, h1 h2, h3⟩ h1 hc)

variable {H} in
lemma _root_.HexMap.Con.hex {h : G} {A : Finset G} (hA : Con H h A) {g : G} (hg : g ∈ A) :
    Con H h (A ∪ H.hex3 (H.α g)) := by
  have hs := (H.mem_hex3 (y := H.α g)).2 rfl
  refine Con.add hA (fun B hB _ h1 hc => H.hex3_sub hB ?_) ⟨g, hg, hs⟩
  exact hc g (h1 hg) (Finset.mem_union_left _ hg) (Finset.mem_union_right _ hs)

variable (W : Submodule ℚ (Dual ℚ (flow H H.V H.V)))

/-- The cost of a class. -/
noncomputable def kost (Q : Finset G) : ℕ := Q.card + 3 * (H.sites Q).card - H.val W Q

open Classical in
/-- The classes without sites. -/
noncomputable def inn : Finset G := H.V.filter fun g => H.sites (H.cls W g) = ∅

open Classical in
/-- The component of `h` in the classes without sites. -/
noncomputable def comp (h : G) : Finset G :=
  Finset.univ.filter fun g => ∀ A : Finset G, TC H A → h ∈ A →
    (∀ g ∈ A, H.α g ∈ H.inn W → H.α g ∈ A) → g ∈ A

lemma mem_comp {h g : G} : g ∈ H.comp W h ↔ ∀ A : Finset G, TC H A → h ∈ A →
    (∀ g ∈ A, H.α g ∈ H.inn W → H.α g ∈ A) → g ∈ A := by simp [comp]

lemma mem_inn {g : G} : g ∈ H.inn W ↔ g ∈ H.V ∧ H.sites (H.cls W g) = ∅ := by simp [inn]

lemma cls_sub_V {q : G} (hq : q ∈ H.V) : H.cls W q ⊆ H.V := fun _ hg =>
  (H.mem_cls W).1 hg _ (H.Cl_V W) hq

lemma inn_cls {g k : G} (hg : g ∈ H.inn W) (hk : k ∈ H.cls W g) : k ∈ H.inn W := by
  rw [mem_inn] at hg ⊢
  exact ⟨H.cls_sub_V W hg.1 hk, by rw [H.cls_eq W hk]; exact hg.2⟩

lemma inn_TC : TC H (H.inn W) := fun g hg =>
  H.inn_cls W hg ((H.Cl_cls W g).1 _ (H.self_cls W g))

lemma comp_TC (h : G) : TC H (H.comp W h) := fun g hg => by
  rw [mem_comp] at hg ⊢; exact fun A hA hh hc => hA _ (hg A hA hh hc)

lemma comp_a {h g : G} (hg : g ∈ H.comp W h) (ha : H.α g ∈ H.inn W) : H.α g ∈ H.comp W h := by
  rw [mem_comp] at hg ⊢; exact fun A hA hh hc => hc _ (hg A hA hh hc) ha

lemma self_comp (h : G) : h ∈ H.comp W h := (H.mem_comp W).2 fun _ _ hh _ => hh

lemma comp_sub {h : G} (hh : h ∈ H.inn W) : H.comp W h ⊆ H.inn W := fun _ hg =>
  (H.mem_comp W).1 hg _ (H.inn_TC W) hh fun _ _ h => h

lemma comp_con (h : G) : Con H h (H.comp W h) := by
  refine ⟨H.self_comp W h, fun B hB hB' hc => ?_⟩
  have : H.comp W h ⊆ B ∩ H.comp W h := fun g hg => (H.mem_comp W).1 hg _ (hB.inter (H.comp_TC W h))
    (Finset.mem_inter.2 ⟨hB', H.self_comp W h⟩) fun g hg ha => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hg
      have h3 := H.comp_a W h2 ha
      exact Finset.mem_inter.2 ⟨hc g h1 h2 h3, h3⟩
  exact fun g hg => (Finset.mem_inter.1 (this hg)).1

lemma comp_cls {h g : G} (hh : h ∈ H.inn W) (hg : g ∈ H.comp W h) : H.cls W g ⊆ H.comp W h := by
  have hi := H.comp_sub W hh hg
  have : H.cls W g ⊆ H.comp W h ∩ H.cls W g := fun k hk => (H.mem_cls W).1 hk _
    ⟨(H.comp_TC W h).inter (H.Cl_cls W g).1, fun x hx hl hv => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
      have h3 := (H.Cl_cls W g).2 x h2 hl hv
      exact Finset.mem_inter.2 ⟨H.comp_a W h1 (H.inn_cls W hi h3), h3⟩⟩
    (Finset.mem_inter.2 ⟨hg, H.self_cls W g⟩)
  exact fun k hk => (Finset.mem_inter.1 (this hk)).1

/-- A class is connected, seen from one of its darts. -/
lemma cls_conn {q : G} {B : Finset G} (hB : TC H B) (hq : q ∈ B)
    (hc : ∀ g ∈ B, g ∈ H.cls W q → H.α g ∈ H.cls W q → H.α g ∈ B) : H.cls W q ⊆ B := by
  have : H.cls W q ⊆ B ∩ H.cls W q := fun k hk => (H.mem_cls W).1 hk _
    ⟨hB.inter (H.Cl_cls W q).1, fun x hx hl hv => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
      have h3 := (H.Cl_cls W q).2 x h2 hl hv
      exact Finset.mem_inter.2 ⟨hc x h1 h2 h3, h3⟩⟩
    (Finset.mem_inter.2 ⟨hq, H.self_cls W q⟩)
  exact fun k hk => (Finset.mem_inter.1 (this hk)).1

/-- Arithmetic for the size of a class without sites. -/
lemma size_arith {n v c k : ℕ} (hk : k + v = n) (h1 : v + 3 ≤ n) (h2 : v + 3 * c ≤ n + 12)
    (h15 : k ≤ 15) (h3 : n % 3 = 0) (h4 : v % 6 = 0) (h5 : n ≤ c * (2 * c + 2)) (h6 : 12 ≤ n → 6 ≤ c) :
    n ≤ 14 * k ∧ c ≤ 9 := by
  have hc : c ≤ 9 := by omega
  refine ⟨?_, hc⟩
  interval_cases c <;> omega

end Zig
end HexMap
