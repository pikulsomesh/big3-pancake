import VertexLink.Graph

/-! Sets with few neighbours when two points never have more than two common neighbours, for the degrees 8 and 10
(a part of Lemma 3 of `lovasz/VERTEX_LINK.md`, with its own shorter proof). -/

namespace VertexLink

open Finset
open Classical

variable {V : Type*} [Fintype V] {G : Type*} [Group G] [MulAction G V] {E : V → V → Prop} {m : ℕ}

/-- For each arc there is a symmetry that fixes both ends and moves one common neighbour to another one. -/
def Swap (G : Type*) [Group G] [MulAction G V] (E : V → V → Prop) : Prop :=
  ∀ x y, E x y → ∃ (p q : V) (g : G), p ≠ q ∧ (E x p ∧ E y p) ∧ (E x q ∧ E y q) ∧ g • x = x ∧ g • y = y ∧ g • p = q

namespace Surf

/-- Counting pairs of points of `A` with a common neighbour. -/
lemma sq_sum (H : Surf G E m 2 2) (A : Finset V) :
    ∑ u : V, (nb E u ∩ A).card * (nb E u ∩ A).card + 2 * A.card ≤ A.card * m + 2 * (A.card * A.card) := by
  have h2 : ∑ u : V, (nb E u ∩ A).card * (nb E u ∩ A).card = ∑ x ∈ A, ∑ y ∈ A, (nb E x ∩ nb E y).card := by
    have e : ∀ u : V, (nb E u ∩ A).card * (nb E u ∩ A).card =
        ∑ x ∈ A, ∑ y ∈ A, if u ∈ nb E x ∩ nb E y then 1 else 0 := fun u => by
      have h3 : (nb E u ∩ A).card = ∑ x ∈ A, if u ∈ nb E x then 1 else 0 := by
        rw [← card_filter]
        refine congrArg card (Finset.ext fun x => ?_)
        simp only [mem_inter, mem_nb, mem_filter]
        exact ⟨fun h => ⟨h.2, H.symm _ _ h.1⟩, fun h => ⟨H.symm _ _ h.2, h.1⟩⟩
      rw [h3, sum_mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h4 : u ∈ nb E x <;> by_cases h5 : u ∈ nb E y <;> simp [h4, h5]
    rw [sum_congr rfl fun u _ => e u, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← card_filter]
    exact congrArg card (Finset.ext fun u => by simp)
  rw [h2]
  have e1 : 2 * A.card = ∑ x ∈ A, ∑ y ∈ A, if x = y then 2 else 0 := by
    rw [sum_congr rfl fun x hx => (by simp [hx] : (∑ y ∈ A, if x = y then 2 else 0) = 2), sum_const,
      smul_eq_mul, mul_comm]
  have e2 : A.card * m = ∑ x ∈ A, ∑ y ∈ A, if x = y then m else 0 := by
    rw [sum_congr rfl fun x hx => (by simp [hx] : (∑ y ∈ A, if x = y then m else 0) = m), sum_const, smul_eq_mul]
  have e3 : 2 * (A.card * A.card) = ∑ x ∈ A, ∑ y ∈ A, 2 := by simp only [sum_const, smul_eq_mul]; ring
  rw [e1, e2, e3]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy; simp [H.deg]
  · simp only [hxy, ite_false, add_zero, zero_add]
    by_cases h : E x y
    · exact (H.cod₁ x y h).le
    · exact H.cod x y hxy h

/-- The inequality for a set with few neighbours. -/
lemma few_nb (H : Surf G E m 2 2) (A : Finset V) :
    (Tutte.bdry E A).card * (ins E A * ins E A) + A.card * (out E A * out E A) + (Tutte.bdry E A).card * A.card * (2 * A.card) ≤
      (Tutte.bdry E A).card * A.card * (A.card * m + 2 * (A.card * A.card)) := by
  set B := Tutte.bdry E A
  have h0 := H.sq_sum A
  have h1 : ins E A * ins E A ≤ A.card * ∑ u ∈ A, (nb E u ∩ A).card * (nb E u ∩ A).card := by
    have := sq_sum_le_card_mul_sum_sq (s := A) (f := fun u => (nb E u ∩ A).card)
    simp only [pow_two, Nat.cast_id] at this
    exact this
  have h2 : out E A = ∑ u ∈ B, (nb E u ∩ A).card := by
    have e : ∀ u ∈ B, (nb E u ∩ A).card = ∑ x ∈ A, if E x u then 1 else 0 := fun u _ => by
      rw [← card_filter]
      refine congrArg card (Finset.ext fun x => ?_)
      simp only [mem_inter, mem_nb, mem_filter]
      exact ⟨fun h => ⟨h.2, H.symm _ _ h.1⟩, fun h => ⟨H.symm _ _ h.2, h.1⟩⟩
    rw [sum_congr rfl e, sum_comm, out]
    refine sum_congr rfl fun x hx => ?_
    rw [← card_filter]
    refine congrArg card (Finset.ext fun u => ?_)
    rw [mem_sdiff, mem_nb, mem_filter]
    exact ⟨fun h => ⟨Tutte.mem_bdry.2 ⟨h.2, x, hx, h.1⟩, h.1⟩, fun h => ⟨h.2, (Tutte.mem_bdry.1 h.1).1⟩⟩
  have h3 : out E A * out E A ≤ B.card * ∑ u ∈ B, (nb E u ∩ A).card * (nb E u ∩ A).card := by
    have := sq_sum_le_card_mul_sum_sq (s := B) (f := fun u => (nb E u ∩ A).card)
    simp only [pow_two, Nat.cast_id] at this
    rwa [h2]
  have h4 : ∑ u ∈ A, (nb E u ∩ A).card * (nb E u ∩ A).card + ∑ u ∈ B, (nb E u ∩ A).card * (nb E u ∩ A).card ≤
      ∑ u : V, (nb E u ∩ A).card * (nb E u ∩ A).card := by
    rw [← sum_union (disjoint_right.2 fun x hx h => (Tutte.mem_bdry.1 hx).1 h)]
    exact sum_le_sum_of_subset (subset_univ _)
  have h5 := Nat.mul_le_mul_left B.card h1
  have h6 := Nat.mul_le_mul_left A.card h3
  have h7 := Nat.mul_le_mul_left (B.card * A.card) (Nat.add_le_add_right h4 (2 * A.card) |>.trans h0)
  nlinarith

/-- A set that contains with a point all its neighbours is empty or everything. -/
lemma closed_univ (H : Surf G E m 2 2) (A : Finset V) (hA : A.Nonempty) (h : ∀ x ∈ A, ∀ y, E x y → y ∈ A) (y : V) :
    y ∈ A := by
  by_contra hy
  obtain ⟨z, hz⟩ := H.arc.conn A hA fun h' => hy (h' ▸ mem_univ y)
  obtain ⟨h1, x, hx, h2⟩ := Tutte.mem_bdry.1 hz
  exact h1 (h x hx z h2)

/-- A smallest set does not have few neighbours. -/
lemma atom (H : Surf G E m 2 2) (hS : Swap G E) (hm : m = 8 ∨ m = 10) {A : Finset V} (h2 : 2 ≤ A.card)
    (hfar : (Tutte.far E A).Nonempty) (hb : (Tutte.bdry E A).card ≤ m + 1)
    (tr : ∀ g : G, 2 ≤ (A ∩ A.image fun x => g • x).card → (A.image fun x => g • x) = A) : False := by
  obtain ⟨o, ho⟩ := hfar
  have ho := Tutte.mem_far.1 ho
  have ne : ∀ {x y}, E x y → x ≠ y := fun h h' => H.arc.irr _ (h' ▸ h)
  have two : ∀ g : G, ∀ u v, u ≠ v → u ∈ A → v ∈ A → g • u ∈ A → g • v ∈ A → ∀ w ∈ A, g • w ∈ A := by
    intro g u v huv hu hv hu' hv' w hw
    have : (A.image fun x => g • x) = A := tr g (by
      refine (card_pair fun h => huv (MulAction.injective g h)).ge.trans (card_le_card fun x hx => ?_)
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.2 ⟨hu', mem_image_of_mem _ hu⟩
      · exact mem_inter.2 ⟨hv', mem_image_of_mem _ hv⟩)
    rw [← this]; exact mem_image_of_mem _ hw
  -- arcs inside `A` look alike
  have alike : ∀ x ∈ A, ∀ y ∈ A, E x y → ∀ x' ∈ A, ∀ y' ∈ A, E x' y' → ∃ g : G, g • x = x' ∧ ∀ w, g • w ∈ A ↔ w ∈ A := by
    intro x hx y hy h x' hx' y' hy' h'
    obtain ⟨g, rfl, rfl⟩ := H.arc.tr _ _ _ _ h h'
    refine ⟨g, rfl, fun w => ⟨fun hw => ?_, two g x y (ne h) hx hy hx' hy' w⟩⟩
    have := two g⁻¹ (g • x) (g • y) (ne h') hx' hy' (by rwa [inv_smul_smul]) (by rwa [inv_smul_smul]) _ hw
    rwa [inv_smul_smul] at this
  -- no point has all its neighbours in `A`
  have nofull : ∀ x ∈ A, ∃ y, E x y ∧ y ∉ A := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have := H.closed_univ (A.filter fun u => ∀ y, E u y → y ∈ A) ⟨x, mem_filter.2 ⟨hx, hcon⟩⟩ (by
      intro u hu v huv
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      have hv := h2 v huv
      refine mem_filter.2 ⟨hv, fun w hw => ?_⟩
      obtain ⟨g, g1, g2⟩ := alike u h1 v hv huv v hv u h1 (H.symm _ _ huv)
      have h3 := H.arc.inv g⁻¹ _ _ hw
      rw [← g1, inv_smul_smul] at h3
      have := (g2 _).2 (h2 _ h3)
      rwa [smul_inv_smul] at this) o
    exact ho.1 (mem_filter.1 this).1
  -- no triangle in `A`
  have both : ∀ x ∈ A, ∀ y ∈ A, E x y → ∀ z ∈ A, E x z → E y z → ∀ z', E x z' → E y z' → z' ∈ A := by
    intro x hx y hy h z hz h1 h2 z' h3 h4
    obtain ⟨p, q, g, hpq, ⟨p1, p2⟩, ⟨q1, q2⟩, g1, g2, g3⟩ := hS x y h
    have e : ({p, q} : Finset V) = nb E x ∩ nb E y := eq_of_subset_of_card_le (by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp [mem_nb, *]) (by rw [H.cod₁ x y h, card_pair hpq])
    have hz1 : z = p ∨ z = q := by
      have : z ∈ nb E x ∩ nb E y := by simp [mem_nb, *]
      rw [← e] at this; simpa using this
    have hz2 : z' = p ∨ z' = q := by
      have : z' ∈ nb E x ∩ nb E y := by simp [mem_nb, *]
      rw [← e] at this; simpa using this
    have i1 : g⁻¹ • x = x := by rw [inv_smul_eq_iff, g1]
    have i2 : g⁻¹ • y = y := by rw [inv_smul_eq_iff, g2]
    have i3 : g⁻¹ • q = p := by rw [inv_smul_eq_iff, g3]
    rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
    · exact hz
    · rw [← g3]; exact two g x y (ne h) hx hy (by rwa [g1]) (by rwa [g2]) _ hz
    · rw [← i3]; exact two g⁻¹ x y (ne h) hx hy (by rwa [i1]) (by rwa [i2]) _ hz
    · exact hz
  have notri : ∀ x ∈ A, ∀ f, Rot E m x f → ∀ k, f k ∈ A → f (k + 1) ∉ A := by
    intro x hx f R k h1 h2
    have all : ∀ n, f (k + n) ∈ A ∧ f (k + n + 1) ∈ A := by
      intro n
      induction n with
      | zero => exact ⟨h1, h2⟩
      | succ n ih =>
        refine ⟨ih.2, both x hx _ ih.2 (R.at' _) _ ih.1 (R.at' _) (H.symm _ _ (R.next _)) _ (R.at' _) (R.next _)⟩
    obtain ⟨y, hy, hyA⟩ := nofull x hx
    have := mem_nb.2 hy
    rw [← H.rot_mem R] at this
    obtain ⟨i, -, rfl⟩ := mem_image.1 this
    have h3 := (all (i + k * m - k)).1
    have h4 : k ≤ k * m := Nat.le_mul_of_pos_right _ (by omega)
    rw [show k + (i + k * m - k) = i + k * m by omega] at h3
    refine hyA ?_
    have per : ∀ n, f (i + n * m) = f i := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.succ_mul, ← add_assoc, R.per, ih]
    rwa [per] at h3
  -- the number of neighbours inside
  have cnt : ∀ x f, Rot E m x f → (nb E x ∩ A).card = ((range m).filter fun k => f k ∈ A).card := by
    intro x f R
    rw [← H.rot_mem R]
    have : ((range m).filter fun k => f k ∈ A).image f = (range m).image f ∩ A := by
      ext y; simp only [mem_image, mem_filter, mem_inter]
      constructor
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨k, h1, rfl⟩, h2⟩
      · rintro ⟨⟨k, h1, rfl⟩, h2⟩; exact ⟨k, ⟨h1, h2⟩, rfl⟩
    rw [← this, card_image_of_injOn]
    intro k hk k' hk' h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hk hk'
    exact R.inj k hk.1 k' hk'.1 h
  have cnt' : ∀ x f, Rot E m x f → (nb E x ∩ A).card = ((range m).filter fun k => f (k + 1) ∈ A).card :=
    fun x f R => cnt x _ (R.shift 1)
  have half : ∀ x ∈ A, ∀ f, Rot E m x f → 2 * (nb E x ∩ A).card ≤ m ∧
      (2 * (nb E x ∩ A).card = m → ∀ k < m, f k ∈ A ∨ f (k + 1) ∈ A) := by
    intro x hx f R
    have d : Disjoint ((range m).filter fun k => f k ∈ A) ((range m).filter fun k => f (k + 1) ∈ A) :=
      disjoint_left.2 fun k h1 h2 => notri x hx f R k (mem_filter.1 h1).2 (mem_filter.1 h2).2
    have h := card_union_of_disjoint d
    rw [← cnt x f R, ← cnt' x f R] at h
    have s : ((range m).filter fun k => f k ∈ A) ∪ ((range m).filter fun k => f (k + 1) ∈ A) ⊆ range m :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have h3 := card_le_card s
    rw [card_range] at h3
    refine ⟨by omega, fun h4 k hk => ?_⟩
    have h5 := eq_of_subset_of_card_le s (by rw [card_range]; omega)
    have h6 := mem_range.2 hk
    rw [← h5, mem_union, mem_filter, mem_filter] at h6
    exact h6.imp And.right And.right
  -- not half of the neighbours
  have nohalf : ∀ x ∈ A, 2 * (nb E x ∩ A).card ≠ m := by
    intro x hx h
    -- every point of `A` with a neighbour in `A` is like `x`
    have hx1 : 0 < (nb E x ∩ A).card := by omega
    obtain ⟨y, hy⟩ := card_pos.1 hx1
    obtain ⟨hy, hyA⟩ := mem_inter.1 hy
    have same : ∀ u ∈ A, ∀ v ∈ A, E u v → 2 * (nb E u ∩ A).card = m := by
      intro u hu v hv huv
      obtain ⟨g, rfl, g2⟩ := alike x hx y hyA (mem_nb.1 hy) u hu v hv huv
      rw [← h]
      congr 1
      symm
      refine card_bij (fun w _ => g • w) (fun w hw => ?_) (fun _ _ _ _ h => MulAction.injective g h) fun w hw => ?_
      · obtain ⟨h1, h2⟩ := mem_inter.1 hw
        exact mem_inter.2 ⟨mem_nb.2 (H.arc.inv g _ _ (mem_nb.1 h1)), (g2 _).2 h2⟩
      · obtain ⟨h1, h2⟩ := mem_inter.1 hw
        refine ⟨g⁻¹ • w, mem_inter.2 ⟨mem_nb.2 ?_, (g2 _).1 (by rwa [smul_inv_smul])⟩, smul_inv_smul g w⟩
        have := H.arc.inv g⁻¹ _ _ (mem_nb.1 h1); rwa [inv_smul_smul] at this
    let F := A.filter fun u => 2 * (nb E u ∩ A).card = m
    have nbF : ∀ u ∈ F, ∀ v ∈ A, E u v → v ∈ F := fun u hu v hv h =>
      mem_filter.2 ⟨hv, same v hv u (mem_filter.1 hu).1 (H.symm _ _ h)⟩
    -- a triangle at a point of `F` has a second point in `A`
    have tri : ∀ u ∈ F, ∀ v w, E u v → E u w → E v w → v ∉ A → w ∈ A := by
      intro u hu v w h1 h2 h3 h4
      obtain ⟨huA, hu⟩ := mem_filter.1 hu
      obtain ⟨f, R⟩ := H.rot u
      have := mem_nb.2 h1
      rw [← H.rot_mem R] at this
      obtain ⟨i, hi, rfl⟩ := mem_image.1 this
      have hi := mem_range.1 hi
      have R' := R.shift (i + m - 1)
      have e : f (0 + 1 + (i + m - 1)) = f i := by rw [show 0 + 1 + (i + m - 1) = i + m by omega, R.per]
      have n1 := R'.next 0
      have n2 := R'.next 1
      simp only [e] at n1 n2
      have c : ({f (0 + (i + m - 1)), f (1 + 1 + (i + m - 1))} : Finset V) = nb E u ∩ nb E (f i) :=
        eq_of_subset_of_card_le (by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact mem_inter.2 ⟨mem_nb.2 (R.at' _), mem_nb.2 (H.symm _ _ n1)⟩
          · exact mem_inter.2 ⟨mem_nb.2 (R.at' _), mem_nb.2 n2⟩) (by
          rw [H.cod₁ _ _ h1, card_pair]
          exact fun h => absurd (R'.inj 0 (by omega) 2 (by omega) h) (by norm_num))
      have hw : w ∈ nb E u ∩ nb E (f i) := mem_inter.2 ⟨mem_nb.2 h2, mem_nb.2 h3⟩
      rw [← c, mem_insert, mem_singleton] at hw
      have alt := (half u huA _ R').2 hu
      rcases hw with rfl | rfl
      · exact (alt 0 (by omega)).resolve_right (by simp only [e]; exact h4)
      · exact (alt 1 (by omega)).resolve_left (by simp only [e]; exact h4)
    let C := F ∪ univ.filter fun v => v ∉ A ∧ ∃ u ∈ F, E u v
    have hC := H.closed_univ C ⟨x, mem_union_left _ (mem_filter.2 ⟨hx, h⟩)⟩ (by
      intro u hu v huv
      rcases mem_union.1 hu with hu | hu
      · by_cases hv : v ∈ A
        · exact mem_union_left _ (nbF u hu v hv huv)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hv, u, hu, huv⟩)
      · obtain ⟨-, huA, z, hz, hzu⟩ := mem_filter.1 hu
        obtain ⟨f, R⟩ := H.rot u
        have idx : ∀ y, E u y → ∃ i, i < m ∧ f i = y := fun y hy => by
          have := mem_nb.2 hy
          rw [← H.rot_mem R] at this
          obtain ⟨i, hi, h⟩ := mem_image.1 this
          exact ⟨i, mem_range.1 hi, h⟩
        obtain ⟨i, hi, rfl⟩ := idx z (H.symm _ _ hzu)
        have all : ∀ n, f (i + n) ∈ F := by
          intro n
          induction n with
          | zero => exact hz
          | succ n ih =>
            have h1 := tri _ ih u _ (H.symm _ _ (R.at' _)) (R.next _) (R.at' _) huA
            exact nbF _ ih _ h1 (R.next _)
        obtain ⟨k, hk, rfl⟩ := idx v huv
        have := all (k + m - i)
        rw [show i + (k + m - i) = k + m by omega, R.per] at this
        exact mem_union_left _ this) o
    rcases mem_union.1 hC with h1 | h1
    · exact ho.1 (mem_filter.1 h1).1
    · obtain ⟨-, -, u, hu, h2⟩ := mem_filter.1 h1
      exact ho.2 u (mem_filter.1 hu).1 h2
  -- the numbers
  have key := H.few_nb A
  have e1 := H.out_add_ins A
  have e2 : 2 * ins E A + 2 * A.card ≤ m * A.card := by
    have : ∀ x ∈ A, 2 * (nb E x ∩ A).card + 2 ≤ m := fun x hx => by
      obtain ⟨f, R⟩ := H.rot x
      have h1 := (half x hx f R).1
      have h3 := nohalf x hx
      omega
    have := sum_le_sum this
    rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at this
    rw [ins]; linarith
  generalize (Tutte.bdry E A).card = β at key hb
  generalize ins E A = S at key e1 e2
  generalize out E A = T at key e1
  generalize A.card = s at key e1 e2 h2
  obtain ⟨D, hD⟩ : ∃ D : ℚ, D * s = S := ⟨S / s, by field_simp⟩
  have hs : (2 : ℚ) ≤ s := by exact_mod_cast h2
  have hs0 : (0 : ℚ) < s := by linarith
  have k1 : (T : ℚ) = (m - D) * s := by
    have : (T : ℚ) + S = m * s := by exact_mod_cast e1
    rw [← hD] at this; linarith
  have k2 : 0 ≤ D := by
    by_contra h; push Not at h
    have : (0 : ℚ) ≤ S := Nat.cast_nonneg _
    nlinarith
  have k3 : 2 * D + 2 ≤ m := by
    have : (2 * S + 2 * s : ℚ) ≤ m * s := by exact_mod_cast e2
    rw [← hD] at this
    by_contra h; push Not at h
    nlinarith
  have k4 : (β : ℚ) * (D * D) + s * ((m - D) * (m - D)) ≤ β * (m + 2 * s - 2) := by
    have : (β : ℚ) * (S * S) + s * (T * T) + β * s * (2 * s) ≤ β * s * (s * m + 2 * (s * s)) := by exact_mod_cast key
    rw [k1, ← hD] at this
    by_contra h; push Not at h
    have := mul_lt_mul_of_pos_right h (mul_pos hs0 hs0)
    nlinarith
  have k5 : (β : ℚ) ≤ m + 1 := by exact_mod_cast hb
  have k6 : (0 : ℚ) ≤ β := Nat.cast_nonneg _
  have k7 : (0 : ℚ) < s * ((m - D) * (m - D)) := by
    have : (0 : ℚ) < m - D := by linarith
    positivity
  have k8 : 0 ≤ m + 2 * s - 2 - D * D := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg k6 (by linarith : (0:ℚ) ≤ -(m + 2 * s - 2 - D * D))]
  have k9 : s * ((m - D) * (m - D)) ≤ (m + 1) * (m + 2 * s - 2 - D * D) := by
    have := mul_le_mul_of_nonneg_right k5 k8
    linarith
  rcases hm with rfl | rfl
  · push_cast at k3 k9
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ s - 2) (by nlinarith : (0 : ℚ) ≤ (8 - D) * (8 - D) - 18),
      sq_nonneg (11 * D - 16)]
  · push_cast at k3 k9
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ s - 2) (by nlinarith : (0 : ℚ) ≤ (10 - D) * (10 - D) - 22),
      sq_nonneg (13 * D - 20)]

/-- **A part of Lemma 3.** A set with at least two points inside and two points outside and not next to it has at
least `m + 2` neighbours. -/
theorem many_nb (H : Surf G E m 2 2) (hS : Swap G E) (hm : m = 8 ∨ m = 10) (N : Finset V) (h1 : 2 ≤ N.card)
    (h2 : 2 ≤ (Tutte.far E N).card) : m + 2 ≤ (Tutte.bdry E N).card := by
  by_contra hcon
  push Not at hcon
  have hrev : Tutte.rev E = E := by
    funext x y; exact propext ⟨H.symm _ _, H.symm _ _⟩
  let 𝓕 : Finset (Finset V) := univ.filter fun A => Tutte.ArcTr.Fr E 2 A
  obtain ⟨A₀, hA₀, hmin₀⟩ := exists_min_image 𝓕 (fun A => (Tutte.bdry E A).card) ⟨N, mem_filter.2 ⟨mem_univ _, h1, h2⟩⟩
  obtain ⟨A, hA, hmin⟩ := exists_min_image (𝓕.filter fun A => (Tutte.bdry E A).card ≤ (Tutte.bdry E A₀).card) card
    ⟨A₀, mem_filter.2 ⟨hA₀, le_rfl⟩⟩
  obtain ⟨hA, hAb⟩ := mem_filter.1 hA
  have hFr := (mem_filter.1 hA).2
  have hk : (Tutte.bdry E A).card = (Tutte.bdry E A₀).card := le_antisymm hAb (hmin₀ A hA)
  have low : ∀ N, Tutte.ArcTr.Fr E 2 N → (Tutte.bdry E A₀).card ≤ (Tutte.bdry E N).card := fun N hN =>
    hmin₀ N (mem_filter.2 ⟨mem_univ _, hN⟩)
  have mn : ∀ N, Tutte.ArcTr.Fr E 2 N → (Tutte.bdry E N).card ≤ (Tutte.bdry E A₀).card → A.card ≤ N.card :=
    fun N hN h => hmin N (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hN⟩, h⟩)
  have hfar : A.card ≤ (Tutte.far E A).card := by
    refine mn _ ⟨hFr.2, hFr.1.trans (card_le_card fun x hx => ?_)⟩ ?_
    · exact Tutte.mem_far.2 ⟨fun h => (Tutte.mem_far.1 h).1 hx, fun y hy h => (Tutte.mem_far.1 hy).2 x hx (H.symm _ _ h)⟩
    · have := card_le_card (Tutte.bdry_far E A)
      rw [hrev] at this; omega
  have hN := low N ⟨h1, h2⟩
  exact H.atom hS hm hFr.1 (card_pos.1 (by have := hFr.2; omega)) (by omega)
    (H.arc.translate (by norm_num) hFr hk mn hfar low)

end Surf
end VertexLink
