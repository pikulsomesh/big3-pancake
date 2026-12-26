import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Peeling.Group

/-!
# Symmetric and alternating groups

`fixing n j` is the group of permutations of `0, …, n-1` that fix `j, …, n-1`. We climb from
`fixing n k` to the whole group, using at each step one element of `S` that moves the next point.
-/

namespace Peeling

open Equiv SimpleGraph

variable {n : ℕ}

/-- Permutations of `Fin n` that fix every point from `j` on. -/
def fixing (n j : ℕ) : Subgroup (Perm (Fin n)) where
  carrier := {σ | ∀ i : Fin n, j ≤ i → σ i = i}
  mul_mem' := fun {a b} ha hb i hi => by rw [Perm.mul_apply, hb i hi, ha i hi]
  one_mem' := fun _ _ => rfl
  inv_mem' := fun {a} ha i hi => by rw [Perm.inv_eq_iff_eq, ha i hi]

lemma mem_fixing {j : ℕ} {σ : Perm (Fin n)} : σ ∈ fixing n j ↔ ∀ i : Fin n, j ≤ i → σ i = i :=
  Iff.rfl

lemma fixing_mono {j k : ℕ} (h : j ≤ k) : fixing n j ≤ fixing n k :=
  fun _ hσ i hi => hσ i (h.trans hi)

lemma fixing_top : fixing n n = ⊤ := by
  ext σ; simp only [Subgroup.mem_top, iff_true]
  exact fun i hi => absurd i.2 (by omega)

lemma mem_fixing_of_succ {j : ℕ} (hj : j < n) {σ : Perm (Fin n)} (h : σ ∈ fixing n (j + 1))
    (h' : σ ⟨j, hj⟩ = ⟨j, hj⟩) : σ ∈ fixing n j := by
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with e | e
  · have : i = ⟨j, hj⟩ := Fin.ext e.symm
    rw [this, h']
  · exact h i e

lemma apply_lt {j : ℕ} {σ : Perm (Fin n)} (h : σ ∈ fixing n j) {i : Fin n} (hi : (i : ℕ) < j) :
    (σ i : ℕ) < j := by
  by_contra hc
  have := h (σ i) (by omega)
  have := σ.injective this
  rw [this] at hc; exact hc hi

/-- A moved last point goes below. -/
lemma image_lt {j : ℕ} (hj : j < n) {σ : Perm (Fin n)} (h : σ ∈ fixing n (j + 1))
    (h' : σ ∉ fixing n j) : (σ ⟨j, hj⟩ : ℕ) < j := by
  have h1 := apply_lt h (i := ⟨j, hj⟩) (Nat.lt_succ_self j)
  have h2 : σ ⟨j, hj⟩ ≠ ⟨j, hj⟩ := fun e => h' (mem_fixing_of_succ hj h e)
  have h3 : (σ ⟨j, hj⟩ : ℕ) ≠ j := fun e => h2 (Fin.ext e)
  omega

lemma swap_mem {j : ℕ} {a b : Fin n} (ha : (a : ℕ) < j) (hb : (b : ℕ) < j) :
    swap a b ∈ fixing n j := by
  intro i hi
  exact swap_apply_of_ne_of_ne (fun e => by subst e; omega) (fun e => by subst e; omega)

/-- Elements that fix the image of the last point are in the overlap. -/
lemma mem_overlap {j : ℕ} (hj : j < n) {s m : Perm (Fin n)} (hs : s ∈ fixing n (j + 1))
    (hm : m ∈ fixing n j) (h : m (s ⟨j, hj⟩) = s ⟨j, hj⟩) : m ∈ overlap (fixing n j) s := by
  refine ⟨hm, mem_fixing_of_succ hj ?_ ?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hs)
      (fixing_mono (Nat.le_succ j) hm)) hs
  · rw [Perm.mul_apply, Perm.mul_apply, h, Perm.inv_eq_iff_eq]

/-- Points below `j` that avoid a given point. -/
lemma exists_two {j : ℕ} (hj : j ≤ n) (h3 : 3 ≤ j) (i : Fin n) :
    ∃ p q : Fin n, (p : ℕ) < j ∧ (q : ℕ) < j ∧ p ≠ q ∧ p ≠ i ∧ q ≠ i := by
  have key : ∃ a b : ℕ, a < 3 ∧ b < 3 ∧ a ≠ b ∧ a ≠ i ∧ b ≠ i := by
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · exact ⟨1, 2, by simp⟩
    · exact ⟨0, 2, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨0, 1, by simp⟩
  obtain ⟨a, b, h1, h2, h3', h4, h5⟩ := key
  exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩, by simp; omega, by simp; omega, by simpa using h3',
    fun e => h4 (by rw [← e]), fun e => h5 (by rw [← e])⟩

lemma exists_three {j : ℕ} (hj : j ≤ n) (h4 : 4 ≤ j) (i : Fin n) :
    ∃ p q r : Fin n, (p : ℕ) < j ∧ (q : ℕ) < j ∧ (r : ℕ) < j ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      p ≠ i ∧ q ≠ i ∧ r ≠ i := by
  have key : ∃ a b c : ℕ, a < 4 ∧ b < 4 ∧ c < 4 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      a ≠ i ∧ b ≠ i ∧ c ≠ i := by
    rcases i with ⟨_ | _ | _ | _ | i, hi⟩
    · exact ⟨1, 2, 3, by simp⟩
    · exact ⟨0, 2, 3, by simp⟩
    · exact ⟨0, 1, 3, by simp⟩
    · exact ⟨0, 1, 2, by simp⟩
    · exact ⟨0, 1, 2, by simp⟩
  obtain ⟨a, b, c, h1, h2, h3, h4', h5, h6, h7, h8, h9⟩ := key
  exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, by simp; omega, by simp; omega,
    by simp; omega, by simpa using h4', by simpa using h5, by simpa using h6,
    fun e => h7 (by rw [← e]), fun e => h8 (by rw [← e]), fun e => h9 (by rw [← e])⟩

lemma three_le_card {G : Type*} [Finite G] {A : Set G} {a b c : G} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : 3 ≤ Nat.card A := by
  classical
  have hsub : ({a, b, c} : Set G) ⊆ A := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have := Nat.card_mono (Set.toFinite _) hsub
  rwa [Nat.card_coe_set_eq, Set.ncard_eq_three.2 ⟨a, b, c, h1, h2, h3, rfl⟩] at this

/-- One double coset: `g = h * s * k` once some `h` moves `s j` to `g j`. -/
lemma double_of {j : ℕ} (hj : j < n) {g s h : Perm (Fin n)} (hg : g ∈ fixing n (j + 1))
    (hs : s ∈ fixing n (j + 1)) (hh : h ∈ fixing n j) (he : h (s ⟨j, hj⟩) = g ⟨j, hj⟩) :
    (h * s)⁻¹ * g ∈ fixing n j := by
  refine mem_fixing_of_succ hj ?_ ?_
  · exact Subgroup.mul_mem _ (Subgroup.inv_mem _
      (Subgroup.mul_mem _ (fixing_mono (Nat.le_succ j) hh) hs)) hg
  · rw [Perm.mul_apply, Perm.inv_eq_iff_eq, Perm.mul_apply, he]

/-- `S` has, for each `j` from `k` on, an element that moves `j` and fixes all larger points. -/
def Climbs (S : Set (Perm (Fin n))) (k : ℕ) : Prop :=
  ∀ j, k ≤ j → ∀ hj : j < n, ∃ s ∈ S, s ∈ fixing n (j + 1) ∧ s ⟨j, hj⟩ ≠ ⟨j, hj⟩

variable {S : Set (Perm (Fin n))} {k : ℕ}

theorem connected_symmetric (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hk : 4 ≤ k) (hkn : k ≤ n)
    (hS : Climbs S k) (h : Connected S (fixing n k)) : Connected S (⊤ : Subgroup (Perm (Fin n))) := by
  rw [← fixing_top]
  have key : ∀ j, k ≤ j → j ≤ n → Connected S (fixing n j) := by
    intro j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact fun _ => h
    | succ j hkj ih =>
      intro hj
      have hj' : j < n := hj
      obtain ⟨s₀, hs₀, hs₀K, hs₀j⟩ := hS j hkj hj'
      have hs₀H : s₀ ∉ fixing n j := fun e => hs₀j (e _ (le_refl _))
      refine (ih hj'.le).step (fixing_mono (Nat.le_succ j)) hinv ?_ ?_
      · intro s _ hsK hsH
        obtain ⟨p, q, r, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
          exists_three hj'.le (hk.trans hkj) (s ⟨j, hj'⟩)
        refine three_le_card (a := 1) (b := swap p q) (c := swap q r)
          (mem_overlap hj' hsK (Subgroup.one_mem _) rfl)
          (mem_overlap hj' hsK (swap_mem h1 h2) (swap_apply_of_ne_of_ne h7.symm h8.symm))
          (mem_overlap hj' hsK (swap_mem h2 h3) (swap_apply_of_ne_of_ne h8.symm h9.symm)) ?_ ?_ ?_
        · exact fun e => h4 (swap_eq_one_iff.1 e.symm)
        · exact fun e => h6 (swap_eq_one_iff.1 e.symm)
        · intro e
          have := congrArg (fun σ : Perm (Fin n) => σ p) e
          simp only [swap_apply_left, swap_apply_of_ne_of_ne h4 h5] at this
          exact h4 this.symm
      · intro g hgK hgH
        have a1 := image_lt hj' hs₀K hs₀H
        have a2 := image_lt hj' hgK hgH
        exact ⟨swap (s₀ ⟨j, hj'⟩) (g ⟨j, hj'⟩), swap_mem a1 a2, s₀, hs₀, _,
          double_of hj' hgK hs₀K (swap_mem a1 a2) (swap_apply_left _ _), by group⟩
  exact key n hkn le_rfl

theorem laceable_symmetric (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hodd : ∀ s ∈ S, Perm.sign s = -1)
    (hk : 3 ≤ k) (hkn : k ≤ n) (hS : Climbs S k) (h : Laceable S Perm.sign (fixing n k)) :
    Laceable S Perm.sign (⊤ : Subgroup (Perm (Fin n))) := by
  rw [← fixing_top]
  have key : ∀ j, k ≤ j → j ≤ n → Laceable S Perm.sign (fixing n j) := by
    intro j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact fun _ => h
    | succ j hkj ih =>
      intro hj
      have hj' : j < n := hj
      obtain ⟨s₀, hs₀, hs₀K, hs₀j⟩ := hS j hkj hj'
      have hs₀H : s₀ ∉ fixing n j := fun e => hs₀j (e _ (le_refl _))
      refine (ih hj'.le).step (fixing_mono (Nat.le_succ j)) hinv hodd ?_ ?_
      · intro s _ hsK hsH
        obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := exists_two hj'.le (hk.trans hkj) (s ⟨j, hj'⟩)
        exact ⟨swap p q, mem_overlap hj' hsK (swap_mem h1 h2)
          (swap_apply_of_ne_of_ne h4.symm h5.symm), Perm.sign_swap h3⟩
      · intro g hgK hgH
        have a1 := image_lt hj' hs₀K hs₀H
        have a2 := image_lt hj' hgK hgH
        exact ⟨swap (s₀ ⟨j, hj'⟩) (g ⟨j, hj'⟩), swap_mem a1 a2, s₀, hs₀, _,
          double_of hj' hgK hs₀K (swap_mem a1 a2) (swap_apply_left _ _), by group⟩
  exact key n hkn le_rfl

/-- Even permutations that fix every point from `j` on. -/
def evenFixing (n j : ℕ) : Subgroup (Perm (Fin n)) := fixing n j ⊓ alternatingGroup (Fin n)

lemma cycle_mem {j : ℕ} {a b c : Fin n} (ha : (a : ℕ) < j) (hb : (b : ℕ) < j) (hc : (c : ℕ) < j)
    (h1 : a ≠ b) (h2 : b ≠ c) : swap a b * swap b c ∈ evenFixing n j := by
  refine ⟨Subgroup.mul_mem _ (swap_mem ha hb) (swap_mem hb hc), ?_⟩
  change _ ∈ alternatingGroup (Fin n)
  rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap h1, Perm.sign_swap h2]; decide

theorem connected_alternating (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hev : ∀ s ∈ S, Perm.sign s = 1)
    (hk : 4 ≤ k) (hkn : k ≤ n) (hS : Climbs S k) (h : Connected S (evenFixing n k)) :
    Connected S (alternatingGroup (Fin n)) := by
  have htop : evenFixing n n = alternatingGroup (Fin n) := by
    rw [evenFixing, fixing_top, top_inf_eq]
  rw [← htop]
  have key : ∀ j, k ≤ j → j ≤ n → Connected S (evenFixing n j) := by
    intro j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact fun _ => h
    | succ j hkj ih =>
      intro hj
      have hj' : j < n := hj
      have hev' : ∀ s ∈ S, s ∈ alternatingGroup (Fin n) := fun s hs =>
        Perm.mem_alternatingGroup.2 (hev s hs)
      obtain ⟨s₀, hs₀, hs₀K, hs₀j⟩ := hS j hkj hj'
      have hs₀H : s₀ ∉ fixing n j := fun e => hs₀j (e _ (le_refl _))
      refine (ih hj'.le).step (inf_le_inf_right _ (fixing_mono (Nat.le_succ j))) hinv ?_ ?_
      · intro s hs hsK hsH
        obtain ⟨p, q, r, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
          exists_three hj'.le (hk.trans hkj) (s ⟨j, hj'⟩)
        have hov : ∀ m ∈ evenFixing n j, m (s ⟨j, hj'⟩) = s ⟨j, hj'⟩ →
            m ∈ overlap (evenFixing n j) s := by
          intro m hm he
          have := mem_overlap hj' hsK.1 hm.1 he
          exact ⟨hm, this.2, Subgroup.mul_mem _ (Subgroup.mul_mem _
            (Subgroup.inv_mem _ (hev' s hs)) hm.2) (hev' s hs)⟩
        refine three_le_card (a := 1) (b := swap p q * swap q r) (c := swap r q * swap q p)
          (hov _ (Subgroup.one_mem _) rfl)
          (hov _ (cycle_mem h1 h2 h3 h4 h6) ?_) (hov _ (cycle_mem h3 h2 h1 h6.symm h4.symm) ?_)
          ?_ ?_ ?_
        · rw [Perm.mul_apply, swap_apply_of_ne_of_ne h8.symm h9.symm,
            swap_apply_of_ne_of_ne h7.symm h8.symm]
        · rw [Perm.mul_apply, swap_apply_of_ne_of_ne h8.symm h7.symm,
            swap_apply_of_ne_of_ne h9.symm h8.symm]
        · intro e
          have := congrArg (fun σ : Perm (Fin n) => σ p) e
          simp only [Perm.mul_apply, Perm.one_apply, swap_apply_of_ne_of_ne h4 h5,
            swap_apply_left] at this
          exact h4 this
        · intro e
          have := congrArg (fun σ : Perm (Fin n) => σ p) e
          simp only [Perm.mul_apply, Perm.one_apply, swap_apply_right] at this
          exact h5 this
        · intro e
          have := congrArg (fun σ : Perm (Fin n) => σ p) e
          simp only [Perm.mul_apply, swap_apply_of_ne_of_ne h4 h5, swap_apply_left,
            swap_apply_right] at this
          exact h6 this
      · intro g hgK hgH
        have a1 := image_lt hj' hs₀K hs₀H
        have a2 := image_lt hj' hgK.1 (fun e => hgH ⟨e, hgK.2⟩)
        obtain ⟨m, hm, he⟩ : ∃ m ∈ evenFixing n j, m (s₀ ⟨j, hj'⟩) = g ⟨j, hj'⟩ := by
          by_cases hab : s₀ ⟨j, hj'⟩ = g ⟨j, hj'⟩
          · exact ⟨1, Subgroup.one_mem _, hab⟩
          · obtain ⟨p, q, h1, h2, h3, h4, h5⟩ :=
              exists_two hj'.le ((by omega : 3 ≤ k).trans hkj) (s₀ ⟨j, hj'⟩)
            obtain ⟨c, hc, hc1, hc2⟩ : ∃ c : Fin n, (c : ℕ) < j ∧ c ≠ s₀ ⟨j, hj'⟩ ∧
                c ≠ g ⟨j, hj'⟩ := by
              by_cases hp : p = g ⟨j, hj'⟩
              · exact ⟨q, h2, h5, fun e => h3 (hp.trans e.symm)⟩
              · exact ⟨p, h1, h4, hp⟩
            refine ⟨_, cycle_mem a2 hc a1 hc2.symm hc1, ?_⟩
            rw [Perm.mul_apply, swap_apply_right, swap_apply_right]
        exact ⟨m, hm, s₀, hs₀, _, ⟨double_of hj' hgK.1 hs₀K hm.1 he, Subgroup.mul_mem _
          (Subgroup.inv_mem _ (Subgroup.mul_mem _ hm.2 (hev' _ hs₀))) hgK.2⟩, by group⟩
  exact key n hkn le_rfl

/-! ### The first step, on four points -/

/-- The permutations of the first `k` points, inside those of `n` points. -/
noncomputable def incl (h : k ≤ n) : Perm (Fin k) →* Perm (Fin n) :=
  Perm.viaEmbeddingHom (Fin.castLEEmb h)

lemma incl_apply (h : k ≤ n) (σ : Perm (Fin k)) (i : Fin k) :
    incl h σ (Fin.castLE h i) = Fin.castLE h (σ i) :=
  Perm.viaEmbedding_apply σ (Fin.castLEEmb h) i

lemma incl_apply_ge (h : k ≤ n) (σ : Perm (Fin k)) (i : Fin n) (hi : k ≤ i) :
    incl h σ i = i := by
  refine Perm.viaEmbedding_apply_of_notMem σ (Fin.castLEEmb h) i ?_
  rintro ⟨a, rfl⟩
  exact absurd a.2 (not_lt.2 hi)

lemma incl_injective (h : k ≤ n) : Function.Injective (incl h) :=
  Perm.viaEmbeddingHom_injective _

lemma mem_fixing_iff_incl (h : k ≤ n) {τ : Perm (Fin n)} :
    τ ∈ fixing n k ↔ ∃ σ, incl h σ = τ := by
  constructor
  · intro hτ
    let f : Fin k → Fin k := fun i => ⟨τ (Fin.castLE h i), apply_lt hτ i.2⟩
    have hf : Function.Injective f := by
      intro a b hab
      have : τ (Fin.castLE h a) = τ (Fin.castLE h b) := Fin.ext (by simpa [f] using hab)
      exact Fin.castLE_injective h (τ.injective this)
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
    ext i
    by_cases hi : (i : ℕ) < k
    · have : i = Fin.castLE h ⟨i, hi⟩ := rfl
      rw [this, incl_apply]; rfl
    · rw [incl_apply_ge h _ i (by omega), hτ i (by omega)]
  · rintro ⟨σ, rfl⟩ i hi
    exact incl_apply_ge h σ i hi

lemma sign_incl (h : k ≤ n) (σ : Perm (Fin k)) : Perm.sign (incl h σ) = Perm.sign σ := by
  classical
  have e : incl h σ = Perm.viaEmbedding σ (Fin.castLEEmb h) := rfl
  rw [e, Perm.viaEmbedding]
  convert Perm.sign_extendDomain σ (Equiv.ofInjective _ (Fin.castLEEmb h).2)

lemma hamPath_incl (h : k ≤ n) {T : Set (Perm (Fin k))} (hT : ∀ t ∈ T, incl h t ∈ S)
    {A : Set (Perm (Fin k))} {u v : Perm (Fin k)} (hp : HamPath (Arc T) A u v) :
    HamPath (Arc S) (incl h '' A) (incl h u) (incl h v) := by
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := hp
  refine ⟨l.map (incl h), h1.map (incl_injective h), ?_, by simp [h3], by simp [h4], ?_⟩
  · refine (List.isChain_map _).2 (h2.imp fun x y hxy => ?_)
    have := hT _ hxy
    rwa [map_mul, map_inv] at this
  · intro x; simp [List.mem_map, h5]

/-- **Symmetric groups, connected case.** `T` is a set of permutations of `k ≥ 4` points whose Cayley
graph is Hamilton-connected. If `S` contains `T` and, for each later point, an element that moves
this point and fixes all larger ones, the Cayley graph of `S` has a Hamilton cycle, and any two
vertices are joined by a Hamilton path. No other condition is put on `S`. -/
theorem symmetric_connected (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hk : 4 ≤ k) (hkn : k ≤ n)
    {T : Set (Perm (Fin k))} (hT : ∀ t ∈ T, incl hkn t ∈ S) (hTc : Connected T ⊤)
    (hS : Climbs S k) : Connected S (⊤ : Subgroup (Perm (Fin n))) := by
  refine connected_symmetric hinv hk hkn hS ?_
  intro u hu v hv huv
  obtain ⟨a, rfl⟩ := (mem_fixing_iff_incl hkn).1 hu
  obtain ⟨b, rfl⟩ := (mem_fixing_iff_incl hkn).1 hv
  have := hamPath_incl hkn hT (hTc a trivial b trivial (fun e => huv (by rw [e])))
  convert this using 1
  ext x; simpa using mem_fixing_iff_incl hkn

/-- **Symmetric groups, bipartite case.** The same with odd permutations and `k ≥ 3`. -/
theorem symmetric_laceable (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hodd : ∀ s ∈ S, Perm.sign s = -1)
    (hk : 3 ≤ k) (hkn : k ≤ n)
    {T : Set (Perm (Fin k))} (hT : ∀ t ∈ T, incl hkn t ∈ S) (hTc : Laceable T Perm.sign ⊤)
    (hS : Climbs S k) : Laceable S Perm.sign (⊤ : Subgroup (Perm (Fin n))) := by
  refine laceable_symmetric hinv hodd hk hkn hS ?_
  intro u hu v hv huv
  obtain ⟨a, rfl⟩ := (mem_fixing_iff_incl hkn).1 hu
  obtain ⟨b, rfl⟩ := (mem_fixing_iff_incl hkn).1 hv
  have := hamPath_incl hkn hT (hTc a trivial b trivial (by simpa [sign_incl] using huv))
  convert this using 1
  ext x; simpa using mem_fixing_iff_incl hkn

/-- **Alternating groups.** -/
theorem alternating_connected (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hev : ∀ s ∈ S, Perm.sign s = 1)
    (hk : 4 ≤ k) (hkn : k ≤ n)
    {T : Set (Perm (Fin k))} (hT : ∀ t ∈ T, incl hkn t ∈ S)
    (hTc : Connected T (alternatingGroup (Fin k)))
    (hS : Climbs S k) : Connected S (alternatingGroup (Fin n)) := by
  refine connected_alternating hinv hev hk hkn hS ?_
  intro u hu v hv huv
  obtain ⟨a, rfl⟩ := (mem_fixing_iff_incl hkn).1 hu.1
  obtain ⟨b, rfl⟩ := (mem_fixing_iff_incl hkn).1 hv.1
  have ev : ∀ c : Perm (Fin k), incl hkn c ∈ alternatingGroup (Fin n) ↔
      c ∈ alternatingGroup (Fin k) := fun c => by
    rw [Perm.mem_alternatingGroup, Perm.mem_alternatingGroup, sign_incl]
  have := hamPath_incl hkn hT
    (hTc a ((ev a).1 hu.2) b ((ev b).1 hv.2) (fun e => huv (by rw [e])))
  convert this using 1
  ext x
  constructor
  · intro hx
    obtain ⟨c, rfl⟩ := (mem_fixing_iff_incl hkn).1 hx.1
    exact ⟨c, (ev c).1 hx.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(mem_fixing_iff_incl hkn).2 ⟨c, rfl⟩, (ev c).2 hc⟩

end Peeling
