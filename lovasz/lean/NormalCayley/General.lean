import NormalCayley.Main

/-!
# Connection sets closed under conjugation: all finite groups

If `S` is closed under conjugation and `r, t ∈ S`, then `x, x * r, x * t * r, x * t` is a 4-cycle:
the last side has label `r⁻¹ * t * r`. So the cycle on a coset `x H` can be joined to the one on
`x t H` along any edge. The only problem is that a coset has a limited number of edges. This is
solved by joining some neighbours of a coset to each other instead.
-/

open Equiv

namespace NormalCayley

universe u
variable {G : Type u} [Group G]

/-- A Hamilton cycle on the subset `A`, given by a permutation that fixes everything else. -/
structure Tour (S A : Set G) (σ : Perm G) : Prop where
  out : ∀ x, x ∉ A → σ x = x
  arc : ∀ x ∈ A, x⁻¹ * σ x ∈ S
  one : ∀ x ∈ A, ∀ y, y ∈ A ↔ σ.SameCycle x y

section basic
variable {S A : Set G} {σ : Perm G}

lemma Tour.mem (h : Tour S A σ) {x : G} (hx : x ∈ A) : σ x ∈ A :=
  (h.one x hx _).2 (Perm.sameCycle_apply_right.2 (.refl _ _))

lemma Tour.inv (hS : ∀ s ∈ S, s⁻¹ ∈ S) (h : Tour S A σ) : Tour S A σ⁻¹ := by
  refine ⟨fun x hx => by rw [Perm.inv_eq_iff_eq, h.out x hx], fun x hx => ?_, fun x hx y => ?_⟩
  · have h1 : σ⁻¹ x ∈ A := by rw [h.one x hx, ← Perm.sameCycle_inv, Perm.sameCycle_apply_right]
    simpa using hS _ (h.arc _ h1)
  · rw [h.one x hx, Perm.sameCycle_inv]

/-- A tour of at least three points has no fixed points and no 2-cycles. -/
lemma Tour.ne [Finite G] (h : Tour S A σ) (hA : 3 ≤ A.ncard) {x : G} (hx : x ∈ A) :
    σ x ≠ x ∧ σ (σ x) ≠ x := by
  have key : σ (σ x) ≠ x := by
    intro he
    have hsub : A ⊆ {x, σ x} := by
      intro y hy
      obtain ⟨i, rfl⟩ := ((h.one x hx y).1 hy).exists_nat_pow_eq
      have : ∀ i : ℕ, (σ ^ i) x = x ∨ (σ ^ i) x = σ x := by
        intro i
        induction i with
        | zero => left; rfl
        | succ i ih =>
          rw [pow_succ', Perm.mul_apply]
          rcases ih with ih | ih
          · right; rw [ih]
          · left; rw [ih, he]
      exact this i
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_insert_le x {σ x}
    rw [Set.ncard_singleton] at h2
    omega
  exact ⟨fun h1 => key (by rw [h1, h1]), key⟩

end basic

/-- Two or three consecutive points of a tour with different values in `O`. -/
lemma exists_consecutive [Finite G] {Q : Type*} [Finite Q] {S H : Set G} {τ : Perm G}
    (hτ : Tour S H τ) (hn : 3 ≤ H.ncard) (f : G → Q) (O : Set Q) (hO : O ⊆ f '' H)
    (hc : H.ncard ≤ O.ncard + 1) :
    ∃ u ∈ H, f u ∈ O ∧ f (τ u) ∈ O ∧ f u ≠ f (τ u) ∧
      (H.ncard ≤ O.ncard → f (τ (τ u)) ∈ O ∧ f (τ (τ u)) ≠ f u ∧ f (τ (τ u)) ≠ f (τ u)) := by
  obtain ⟨x, hx⟩ : H.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  by_cases hle : H.ncard ≤ O.ncard
  · have h1 := Set.ncard_image_le (f := f) (Set.toFinite H)
    have h2 : O = f '' H := Set.eq_of_subset_of_ncard_le hO (by omega) (Set.toFinite _)
    have h3 : Set.InjOn f H := Set.injOn_of_ncard_image_eq (by rw [← h2]; rw [← h2] at h1; omega)
      (Set.toFinite _)
    have m1 := hτ.mem hx
    have m2 := hτ.mem m1
    refine ⟨x, hx, h2 ▸ ⟨x, hx, rfl⟩, h2 ▸ ⟨_, m1, rfl⟩, fun h => ?_, fun _ =>
      ⟨h2 ▸ ⟨_, m2, rfl⟩, fun h => ?_, fun h => ?_⟩⟩
    · exact (hτ.ne hn hx).1 (h3 hx m1 h).symm
    · exact (hτ.ne hn hx).2 (h3 m2 hx h)
    · exact (hτ.ne hn m1).1 (h3 m2 m1 h)
  by_cases hall : ∀ u ∈ H, f u ∈ O
  · by_contra hcon
    have hst : ∀ u ∈ H, f (τ u) = f u := by
      intro u hu
      by_contra hne
      exact hcon ⟨u, hu, hall u hu, hall _ (hτ.mem hu), fun h => hne h.symm, fun h => absurd h hle⟩
    have hcst : ∀ y ∈ H, f y = f x := by
      intro y hy
      obtain ⟨i, rfl⟩ := ((hτ.one x hx y).1 hy).exists_nat_pow_eq
      have : ∀ i : ℕ, (τ ^ i) x ∈ H ∧ f ((τ ^ i) x) = f x := by
        intro i
        induction i with
        | zero => exact ⟨hx, rfl⟩
        | succ i ih =>
          rw [pow_succ', Perm.mul_apply]
          exact ⟨hτ.mem ih.1, (hst _ ih.1).trans ih.2⟩
      exact (this i).2
    have : O ⊆ {f x} := by
      rintro _ hq
      obtain ⟨y, hy, rfl⟩ := hO hq
      exact hcst y hy
    have := Set.ncard_le_ncard this (Set.toFinite _)
    rw [Set.ncard_singleton] at this
    omega
  · push Not at hall
    obtain ⟨w, hw, hwO⟩ := hall
    have h0 : O ⊆ f '' (H \ {w}) := by
      rintro _ hq
      obtain ⟨y, hy, rfl⟩ := hO hq
      exact ⟨y, ⟨hy, fun h => hwO (h ▸ hq)⟩, rfl⟩
    have hd := Set.ncard_sdiff_singleton_add_one hw (Set.toFinite _)
    have h1 := Set.ncard_image_le (f := f) (Set.toFinite (H \ {w}))
    have h2 : O = f '' (H \ {w}) := Set.eq_of_subset_of_ncard_le h0 (by omega) (Set.toFinite _)
    have h3 : Set.InjOn f (H \ {w}) := by
      apply Set.injOn_of_ncard_image_eq _ (Set.toFinite _)
      rw [← h2] at h1 ⊢; omega
    have m1 : τ w ∈ H \ {w} := ⟨hτ.mem hw, (hτ.ne hn hw).1⟩
    have m2 : τ (τ w) ∈ H \ {w} := ⟨hτ.mem m1.1, (hτ.ne hn hw).2⟩
    exact ⟨τ w, m1.1, h2 ▸ ⟨_, m1, rfl⟩, h2 ▸ ⟨_, m2, rfl⟩,
      fun h => (hτ.ne hn m1.1).1 (h3 m1 m2 h).symm, fun h => absurd h hle⟩

section glue
variable {S : Set G} {H K : Subgroup G}

/-- Labels that occur in some tour of `H`. -/
def Lab (S : Set G) (H : Subgroup G) : Set G :=
  {r | ∃ κ, Tour S (H : Set G) κ ∧ ∃ c ∈ H, κ c = c * r}

/-- A tour of a union `U` of left cosets of `H` inside `K`. -/
structure State (S : Set G) (H K : Subgroup G) (U : Set G) (σ : Perm G) : Prop where
  tour : Tour S U σ
  cos : ∀ x ∈ U, ∀ h ∈ H, x * h ∈ U
  sub : U ⊆ K

/-- The number of points in the coset of `v` whose arc is not an arc of a tour of `H`. -/
noncomputable def bad (S : Set G) (H : Subgroup G) (σ : Perm G) (v : G) : ℕ :=
  {z | v⁻¹ * z ∈ H ∧ z⁻¹ * σ z ∉ Lab S H}.ncard

/-- The left coset of `w`. -/
def cs (H : Subgroup G) (w : G) : Set G := {z | w⁻¹ * z ∈ H}

lemma cs_eq {v w : G} (h : v⁻¹ * w ∈ H) : cs H v = cs H w := by
  ext z
  have : v⁻¹ * z = v⁻¹ * w * (w⁻¹ * z) := by group
  simp only [cs, Set.mem_ofPred_eq]
  rw [this, H.mul_mem_cancel_left h]

lemma State.mem_iff {U : Set G} {σ : Perm G} (h : State S H K U σ) {x y : G} (hxy : x⁻¹ * y ∈ H) :
    x ∈ U ↔ y ∈ U := by
  constructor
  · intro hx; simpa using h.cos x hx _ hxy
  · intro hy; simpa using h.cos y hy _ (H.inv_mem hxy)

variable [Finite G]

/-- Joining the coset of `x * t` to a tour, along the edge from `x` to `σ x`. -/
lemma State.attach (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (hHK : H ≤ K) {U : Set G} {σ : Perm G} (hσ : State S H K U σ) {x t : G} (hx : x ∈ U)
    (hr : x⁻¹ * σ x ∈ Lab S H) (ht : t ∈ S) (htK : t ∈ K) (hxt : x * t ∉ U) :
    ∃ σ', State S H K (U ∪ cs H (x * t)) σ' ∧ (∀ z ∈ U, z ≠ x → σ' z = σ z) ∧
      ∀ z ∈ cs H (x * t), z ≠ x * t * (x⁻¹ * σ x) → z⁻¹ * σ' z ∈ Lab S H := by
  classical
  set r := x⁻¹ * σ x with hrdef
  have hσx : σ x = x * r := by simp [hrdef]
  obtain ⟨κ, hκ, c, hc, hcr⟩ := hr
  have hκi := hκ.inv hS
  have hrH : r ∈ H := by
    have h1 : c * r ∈ (H : Set G) := hcr ▸ hκ.mem hc
    exact (H.mul_mem_cancel_left hc).1 h1
  have hrS : r ∈ S := hσ.tour.arc x hx
  set g := x * t * c⁻¹ with hg
  let ν : Perm G := Equiv.mulLeft g * κ⁻¹ * (Equiv.mulLeft g)⁻¹
  have hν : ∀ k, ν (g * k) = g * κ⁻¹ k := by intro k; simp [ν]
  have hcs : ∀ z, z ∈ cs H (x * t) ↔ g⁻¹ * z ∈ H := by
    intro z
    have : g⁻¹ * z = c * ((x * t)⁻¹ * z) := by rw [hg]; group
    rw [this, H.mul_mem_cancel_left hc]; rfl
  have hdis : ∀ z ∈ cs H (x * t), z ∉ U := fun z hz h => hxt ((hσ.mem_iff hz).2 h)
  have hνo : ∀ z, z ∉ cs H (x * t) → ν z = z := by
    intro z hz
    have h1 : g⁻¹ * z ∉ (H : Set G) := fun h' => hz ((hcs z).2 h')
    have := hν (g⁻¹ * z)
    rw [hκi.out _ h1] at this
    simpa using this
  have hνm : ∀ z ∈ cs H (x * t), ν z = g * κ⁻¹ (g⁻¹ * z) ∧ ν z ∈ cs H (x * t) := by
    intro z hz
    have h1 := hν (g⁻¹ * z)
    rw [mul_inv_cancel_left] at h1
    refine ⟨h1, (hcs _).2 ?_⟩
    rw [h1, inv_mul_cancel_left]
    exact hκi.mem ((hcs z).1 hz)
  set f := σ * ν with hf
  have hf1 : ∀ z ∈ U, f z = σ z := fun z hz => by
    simp only [hf, Perm.mul_apply]; rw [hνo z fun h => hdis z h hz]
  have hf2 : ∀ z ∈ cs H (x * t), f z = ν z := fun z hz => by
    simp only [hf, Perm.mul_apply]
    exact hσ.tour.out _ (hdis _ (hνm z hz).2)
  set v := x * t * r with hv
  have hvc : v ∈ cs H (x * t) := by
    show (x * t)⁻¹ * v ∈ H
    rw [hv, inv_mul_cancel_left]; exact hrH
  have hxtc : x * t ∈ cs H (x * t) := by simp [cs]
  have hνv : ν v = x * t := by
    have h1 : v = g * κ c := by rw [hv, hg, hcr]; group
    rw [h1, hν]; simp [hg]
  have hp1 : ∀ z ∈ U, ∀ i : ℕ, (f ^ i) z = (σ ^ i) z ∧ (σ ^ i) z ∈ U := by
    intro z hz i
    induction i with
    | zero => exact ⟨rfl, hz⟩
    | succ i ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih.1]
      exact ⟨hf1 _ ih.2, hσ.tour.mem ih.2⟩
  have hp2 : ∀ k ∈ H, ∀ i : ℕ, (f ^ i) (g * k) = g * (κ⁻¹ ^ i) k ∧ (κ⁻¹ ^ i) k ∈ H := by
    intro k hk i
    induction i with
    | zero => exact ⟨rfl, hk⟩
    | succ i ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih.1]
      refine ⟨?_, hκi.mem ih.2⟩
      have h1 : g * (κ⁻¹ ^ i) k ∈ cs H (x * t) := (hcs _).2 (by rw [inv_mul_cancel_left]; exact ih.2)
      exact (hf2 _ h1).trans (hν _)
  have hxv : ¬ f.SameCycle x v := by
    intro hc'
    obtain ⟨i, hi⟩ := hc'.exists_nat_pow_eq
    have := hp1 x hx i
    rw [hi] at this
    exact hdis v hvc (by rw [this.1]; exact this.2)
  have hne : x ≠ v := fun h => hxv (by rw [← h])
  have e1 : (f * swap x v) x = x * t := by
    rw [Perm.mul_apply, swap_apply_left, hf2 v hvc, hνv]
  have e2 : (f * swap x v) v = x * r := by
    rw [Perm.mul_apply, swap_apply_right, hf1 x hx, hσx]
  have e3 : ∀ z, z ≠ x → z ≠ v → (f * swap x v) z = f z := fun z h1 h2 => by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have hreach : ∀ z ∈ U ∪ cs H (x * t), (f * swap x v).SameCycle x z := by
    intro z hz
    apply sameCycle_mul_swap f x v hxv
    rcases hz with hz | hz
    · left
      obtain ⟨i, hi⟩ := ((hσ.tour.one x hx z).1 hz).exists_nat_pow_eq
      exact ⟨i, by rw [zpow_natCast, (hp1 x hx i).1, hi]⟩
    · right
      have h1 := (hcs v).1 hvc
      obtain ⟨i, hi⟩ := ((hκi.one _ h1 (g⁻¹ * z)).1 ((hcs z).1 hz)).exists_nat_pow_eq
      have h2 := (hp2 _ h1 i).1
      rw [mul_inv_cancel_left, hi, mul_inv_cancel_left] at h2
      exact ⟨i, by rw [zpow_natCast, h2]⟩
  have hout : ∀ z, z ∉ U ∪ cs H (x * t) → (f * swap x v) z = z := by
    intro z hz
    have h1 : z ∉ U := fun h => hz (Or.inl h)
    have h2 : z ∉ cs H (x * t) := fun h => hz (Or.inr h)
    rw [e3 z (fun h => h1 (h ▸ hx)) (fun h => h2 (h ▸ hvc))]
    simp only [hf, Perm.mul_apply]
    rw [hνo z h2, hσ.tour.out z h1]
  have hlab : ∀ z ∈ cs H (x * t), z ≠ v → z⁻¹ * (f * swap x v) z ∈ Lab S H ∧
      z⁻¹ * (f * swap x v) z ∈ S := by
    intro z hz hzv
    have h1 := (hcs z).1 hz
    have h2 : z⁻¹ * (f * swap x v) z = (g⁻¹ * z)⁻¹ * κ⁻¹ (g⁻¹ * z) := by
      rw [e3 z (fun h => hdis z hz (h ▸ hx)) hzv, hf2 z hz, (hνm z hz).1]; group
    rw [h2]
    exact ⟨⟨κ⁻¹, hκi, _, h1, (mul_inv_cancel_left _ _).symm⟩, hκi.arc _ h1⟩
  refine ⟨f * swap x v, ⟨⟨hout, ?_, ?_⟩, ?_, ?_⟩, ?_, fun z hz hzv => (hlab z hz hzv).1⟩
  · intro z hz
    by_cases hzx : z = x
    · rw [hzx, e1, inv_mul_cancel_left]; exact ht
    by_cases hzv : z = v
    · rw [hzv, e2, hv]
      have := hconj r⁻¹ _ (hS t ht)
      convert this using 1
      group
    rcases hz with hz | hz
    · rw [e3 z hzx hzv, hf1 z hz]; exact hσ.tour.arc z hz
    · exact (hlab z hz hzv).2
  · intro z hz y
    constructor
    · intro hy; exact (hreach z hz).symm.trans (hreach y hy)
    · intro hzy
      by_contra hy
      obtain ⟨i, hi⟩ := hzy.symm
      rw [Function.IsFixedPt.perm_zpow (hout y hy) i] at hi
      exact hy (hi ▸ hz)
  · rintro z (hz | hz) h hh
    · exact Or.inl (hσ.cos z hz h hh)
    · right
      have : (x * t)⁻¹ * (z * h) = (x * t)⁻¹ * z * h := by group
      show _ ∈ H
      rw [this]; exact H.mul_mem hz hh
  · rintro z (hz | hz)
    · exact hσ.sub hz
    · have h1 : x * t ∈ K := K.mul_mem (hσ.sub hx) htK
      have := K.mul_mem h1 (hHK hz)
      rwa [mul_inv_cancel_left] at this
  · intro z hz hzx
    rw [e3 z hzx (fun h => hdis v hvc (h ▸ hz)), hf1 z hz]

/-- The same, for any two adjacent cosets, with the count of used edges. -/
lemma State.attach' (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (hHK : H ≤ K) {U : Set G} {σ : Perm G} (hσ : State S H K U σ) {v w t : G} (hv : v ∈ U)
    (hw : w ∉ U) (ht : t ∈ S) (htK : t ∈ K) (hvw : (v * t)⁻¹ * w ∈ H)
    (hb : bad S H σ v < Nat.card H) :
    ∃ σ', State S H K (U ∪ cs H w) σ' ∧ bad S H σ' v ≤ bad S H σ v + 1 ∧ bad S H σ' w ≤ 1 ∧
      ∀ y ∈ U, v⁻¹ * y ∉ H → bad S H σ' y ≤ bad S H σ y := by
  -- a free edge
  obtain ⟨x, hxv, hxr⟩ : ∃ x, v⁻¹ * x ∈ H ∧ x⁻¹ * σ x ∈ Lab S H := by
    by_contra hcon
    push Not at hcon
    have h1 : {z | v⁻¹ * z ∈ H ∧ z⁻¹ * σ z ∉ Lab S H} = (fun z => v * z) '' (H : Set G) := by
      ext z
      constructor
      · intro hz; exact ⟨v⁻¹ * z, hz.1, by simp⟩
      · rintro ⟨k, hk, rfl⟩
        have : v⁻¹ * (v * k) ∈ H := by simpa using hk
        exact ⟨this, hcon _ this⟩
    rw [bad, h1, Set.ncard_image_of_injective _ (mul_right_injective v)] at hb
    exact lt_irrefl _ hb
  have hxU : x ∈ U := (hσ.mem_iff hxv).1 hv
  set u := v⁻¹ * x with hu
  have hx : x = v * u := by simp [hu]
  let t' := u⁻¹ * t * u
  have ht' : t' ∈ S := by simpa [t'] using hconj u⁻¹ t ht
  have hxt : (x * t')⁻¹ * w ∈ H := by
    have : (x * t')⁻¹ * w = u⁻¹ * ((v * t)⁻¹ * w) := by rw [hx]; simp only [t']; group
    rw [this]; exact H.mul_mem (H.inv_mem hxv) hvw
  have hcsw : cs H (x * t') = cs H w := cs_eq hxt
  obtain ⟨σ', h1, h2, h3⟩ := hσ.attach hS hconj hHK hxU hxr ht'
    (K.mul_mem (K.mul_mem (K.inv_mem (hHK hxv)) htK) (hHK hxv))
    (fun h => hw ((hσ.mem_iff hxt).1 h))
  rw [hcsw] at h1 h3
  refine ⟨σ', h1, ?_, ?_, ?_⟩
  · have hsub : {z | v⁻¹ * z ∈ H ∧ z⁻¹ * σ' z ∉ Lab S H} ⊆
        insert x {z | v⁻¹ * z ∈ H ∧ z⁻¹ * σ z ∉ Lab S H} := by
      rintro z ⟨hz1, hz2⟩
      by_cases hzx : z = x
      · exact Or.inl hzx
      · right
        rw [h2 z ((hσ.mem_iff hz1).1 hv) hzx] at hz2
        exact ⟨hz1, hz2⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
  · have hsub : {z | w⁻¹ * z ∈ H ∧ z⁻¹ * σ' z ∉ Lab S H} ⊆ {x * t' * (x⁻¹ * σ x)} := by
      rintro z ⟨hz1, hz2⟩
      by_contra hne
      exact hz2 (h3 z hz1 hne)
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_singleton] at this
  · intro y hy hvy
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    rintro z ⟨hz1, hz2⟩
    refine ⟨hz1, ?_⟩
    rwa [h2 z ((hσ.mem_iff hz1).1 hy) ?_] at hz2
    rintro rfl
    apply hvy
    have : v⁻¹ * y = v⁻¹ * z * (y⁻¹ * z)⁻¹ := by group
    rw [this]; exact H.mul_mem hxv (H.inv_mem hz1)

/-- The neighbours of the coset of `v` along `s` that are not yet in `U`. -/
def Out (H : Subgroup G) (s : G) (U : Set G) (v : G) : Set (G ⧸ H) :=
  {q | ∃ u ∈ H, q = (v * u * s : G) ∧ v * u * s ∉ U}

omit [Finite G] in
lemma State.not_mem_of_out {U : Set G} {σ : Perm G} (hσ : State S H K U σ) {s v w : G}
    (h : (w : G ⧸ H) ∈ Out H s U v) : w ∉ U := by
  obtain ⟨u, _, h1, h2⟩ := h
  exact fun hw => h2 ((hσ.mem_iff (QuotientGroup.eq.1 h1)).1 hw)

lemma out_lt {s : G} {U : Set G} {v w : G} (hw : (w : G ⧸ H) ∈ Out H s U v) :
    (Out H s (U ∪ cs H w) v).ncard + 1 ≤ (Out H s U v).ncard := by
  have hsub : Out H s (U ∪ cs H w) v ⊂ Out H s U v := by
    refine ⟨?_, fun h => ?_⟩
    · rintro q ⟨u, hu, h1, h2⟩
      exact ⟨u, hu, h1, fun h => h2 (Or.inl h)⟩
    · obtain ⟨u, _, h1, h2⟩ := h hw
      exact h2 (Or.inr (QuotientGroup.eq.1 h1))
  exact Set.ncard_lt_ncard hsub (Set.toFinite _)

/-- Joining all remaining neighbours directly. -/
lemma State.direct (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (hHK : H ≤ K) {s : G} (hs : s ∈ S) (hsK : s ∈ K) {v : G} (k : ℕ) :
    ∀ (U : Set G) (σ : Perm G), State S H K U σ → v ∈ U → (Out H s U v).ncard = k →
      bad S H σ v + k ≤ Nat.card H →
      ∃ U' σ', State S H K U' σ' ∧ U ⊆ U' ∧ (∀ u ∈ H, v * u * s ∈ U') ∧
        (∀ y ∈ U, v⁻¹ * y ∉ H → bad S H σ' y ≤ bad S H σ y) ∧
        ∀ y ∈ U', y ∉ U → bad S H σ' y ≤ 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro U σ hσ hv hk hb
  by_cases hem : ∀ u ∈ H, v * u * s ∈ U
  · exact ⟨U, σ, hσ, subset_rfl, hem, fun _ _ _ => le_rfl, fun y hy hy' => absurd hy hy'⟩
  push Not at hem
  obtain ⟨u, hu, hw⟩ := hem
  have hmem : ((v * u * s : G) : G ⧸ H) ∈ Out H s U v := ⟨u, hu, rfl, hw⟩
  have hlt := out_lt hmem
  have hadj : (v * (u * s * u⁻¹))⁻¹ * (v * u * s) ∈ H := by
    have : (v * (u * s * u⁻¹))⁻¹ * (v * u * s) = u := by group
    rw [this]; exact hu
  obtain ⟨σ₁, h1, h2, h3, h4⟩ := hσ.attach' hS hconj hHK hv hw (hconj u s hs)
    (K.mul_mem (K.mul_mem (hHK hu) hsK) (K.inv_mem (hHK hu))) hadj (by omega)
  obtain ⟨U', σ', g1, g2, g3, g4, g5⟩ := ih _ (by omega) _ σ₁ h1 (Or.inl hv) rfl (by omega)
  refine ⟨U', σ', g1, fun x hx => g2 (Or.inl hx), g3, ?_, ?_⟩
  · intro y hy hvy
    exact (g4 y (Or.inl hy) hvy).trans (h4 y hy hvy)
  · intro y hy hyU
    by_cases hyw : y ∈ cs H (v * u * s)
    · have hvy : v⁻¹ * y ∉ H := fun h => hyU ((hσ.mem_iff h).1 hv)
      have e : bad S H σ₁ y = bad S H σ₁ (v * u * s) := by
        have := cs_eq (H := H) hyw
        have e' : ∀ z, y⁻¹ * z ∈ H ↔ (v * u * s)⁻¹ * z ∈ H := fun z =>
          (Set.ext_iff.1 this z).symm
        simp only [bad, e']
      exact (g4 y (Or.inr hyw) hvy).trans (e ▸ h3)
    · exact g5 y hy (fun h => h.elim hyU hyw)

omit [Finite G] in
lemma bad_congr {σ : Perm G} {v w : G} (h : v⁻¹ * w ∈ H) : bad S H σ v = bad S H σ w := by
  have e' : ∀ z, v⁻¹ * z ∈ H ↔ w⁻¹ * z ∈ H := fun z => Set.ext_iff.1 (cs_eq (H := H) h) z
  simp only [bad, e']

/-- Bringing in all neighbours of one more coset. -/
lemma State.close (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (hHK : H ≤ K) {τ : Perm G} (hτ : Tour S (H : Set G) τ) (hn : 3 ≤ Nat.card H) {s : G}
    (hs : s ∈ S) (hsK : s ∈ K) {v : G} {U : Set G} {σ : Perm G} (hσ : State S H K U σ)
    (hv : v ∈ U) (hb : bad S H σ v ≤ 2) :
    ∃ U' σ', State S H K U' σ' ∧ U ⊆ U' ∧ (∀ u ∈ H, v * u * s ∈ U') ∧
      (∀ y ∈ U, v⁻¹ * y ∉ H → bad S H σ' y ≤ bad S H σ y) ∧
      ∀ y ∈ U', y ∉ U → bad S H σ' y ≤ 2 := by
  by_cases ho : (Out H s U v).ncard + 2 ≤ Nat.card H
  · obtain ⟨U', σ', g1, g2, g3, g4, g5⟩ :=
      State.direct hS hconj hHK hs hsK _ U σ hσ hv rfl (by omega)
    exact ⟨U', σ', g1, g2, g3, g4, fun y hy hyU => (g5 y hy hyU).trans (by norm_num)⟩
  have hHc : (H : Set G).ncard = Nat.card H := rfl
  let f : G → G ⧸ H := fun u => ((v * u * s : G) : G ⧸ H)
  obtain ⟨a, ha, o1, o2, hne, h3⟩ := exists_consecutive hτ (by omega) f (Out H s U v)
    (by rintro q ⟨u, hu, h1, _⟩; exact ⟨u, hu, h1.symm⟩) (by omega)
  -- one neighbour is joined to `v`, the next one to that neighbour
  have adj1 : ∀ u ∈ H, (v * (u * s * u⁻¹))⁻¹ * (v * u * s) ∈ H := by
    intro u hu
    have : (v * (u * s * u⁻¹))⁻¹ * (v * u * s) = u := by group
    rw [this]; exact hu
  have conjK : ∀ u ∈ H, u * s * u⁻¹ ∈ K := fun u hu =>
    K.mul_mem (K.mul_mem (hHK hu) hsK) (K.inv_mem (hHK hu))
  have adj2 : ∀ u ∈ H, ∃ t ∈ S, t ∈ K ∧ (v * u * s * t)⁻¹ * (v * τ u * s) ∈ H := by
    intro u hu
    refine ⟨s⁻¹ * (u⁻¹ * τ u) * s, by simpa using hconj s⁻¹ _ (hτ.arc u hu),
      K.mul_mem (K.mul_mem (K.inv_mem hsK) (hHK (H.mul_mem (H.inv_mem hu) (hτ.mem hu)))) hsK, ?_⟩
    have : (v * u * s * (s⁻¹ * (u⁻¹ * τ u) * s))⁻¹ * (v * τ u * s) = 1 := by group
    rw [this]; exact H.one_mem
  have fne : ∀ x y, f x ≠ f y → (v * x * s)⁻¹ * (v * y * s) ∉ H := fun x y h h' =>
    h (QuotientGroup.eq.2 h')
  have hvo : ∀ (W : Set G) (ρ : Perm G), State S H K W ρ → v ∈ W → ∀ y, y ∉ W → v⁻¹ * y ∉ H :=
    fun W ρ hρ hvW y hy h => hy ((hρ.mem_iff h).1 hvW)
  set w1 := v * a * s with hw1
  set w2 := v * τ a * s with hw2
  have ha2 := hτ.mem ha
  have n1 : w1 ∉ U := hσ.not_mem_of_out o1
  have n2 : w2 ∉ U := hσ.not_mem_of_out o2
  obtain ⟨σ₁, s1, b1, c1, d1⟩ := hσ.attach' hS hconj hHK hv n1 (hconj a s hs) (conjK a ha)
    (adj1 a ha) (by omega)
  have n2' : w2 ∉ U ∪ cs H w1 := fun h => h.elim n2 (fne _ _ hne)
  have o2' : (w2 : G ⧸ H) ∈ Out H s (U ∪ cs H w1) v := ⟨τ a, ha2, rfl, n2'⟩
  have hw1m : w1 ∈ U ∪ cs H w1 := Or.inr (by simp [cs])
  obtain ⟨t, htS, htK, hadj⟩ := adj2 a ha
  obtain ⟨σ₂, s2, b2, c2, d2⟩ := s1.attach' hS hconj hHK hw1m n2' htS htK hadj (by omega)
  have l1 : (Out H s (U ∪ cs H w1) v).ncard + 1 ≤ (Out H s U v).ncard := out_lt o1
  have l2 := out_lt o2'
  have v1 : w1⁻¹ * v ∉ H := fun h => hvo U σ hσ hv w1 n1 (by simpa using H.inv_mem h)
  have bv2 := d2 v (Or.inl hv) v1
  have w2m : w2 ∈ U ∪ cs H w1 ∪ cs H w2 := Or.inr (by simp [cs])
  have hole : (Out H s U v).ncard ≤ Nat.card H := by
    have h1 : Out H s U v ⊆ f '' (H : Set G) := by
      rintro q ⟨u, hu, h1, _⟩; exact ⟨u, hu, h1.symm⟩
    exact (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  -- the state after two or three steps
  obtain ⟨U₃, σ₃, s3, u3, bv, bo, bn⟩ : ∃ U₃ σ₃, State S H K U₃ σ₃ ∧ U ⊆ U₃ ∧
      bad S H σ₃ v + (Out H s U₃ v).ncard ≤ Nat.card H ∧
      (∀ y ∈ U, v⁻¹ * y ∉ H → bad S H σ₃ y ≤ bad S H σ y) ∧
      ∀ y ∈ U₃, y ∉ U → bad S H σ₃ y ≤ 2 := by
    have old2 : ∀ y ∈ U, v⁻¹ * y ∉ H → bad S H σ₂ y ≤ bad S H σ y := fun y hy h =>
      (d2 y (Or.inl hy) fun h' => n1 ((hσ.mem_iff h').2 hy)).trans (d1 y hy h)
    have new2 : ∀ y ∈ U ∪ cs H w1 ∪ cs H w2, y ∉ U → bad S H σ₂ y ≤ 2 := by
      rintro y ((hy | hy) | hy) hyU
      · exact absurd hy hyU
      · rw [← bad_congr (show w1⁻¹ * y ∈ H from hy)]; omega
      · rw [← bad_congr (show w2⁻¹ * y ∈ H from hy)]; omega
    by_cases hfull : Nat.card H ≤ (Out H s U v).ncard
    swap
    · exact ⟨_, σ₂, s2, fun x hx => Or.inl (Or.inl hx), by omega, old2, new2⟩
    obtain ⟨o3, e1, e2⟩ := h3 hfull
    set w3 := v * τ (τ a) * s with hw3
    have n3 : w3 ∉ U ∪ cs H w1 ∪ cs H w2 := by
      rintro ((h | h) | h)
      · exact hσ.not_mem_of_out o3 h
      · exact fne _ _ e1.symm h
      · exact fne _ _ e2.symm h
    have o3' : (w3 : G ⧸ H) ∈ Out H s (U ∪ cs H w1 ∪ cs H w2) v := ⟨_, hτ.mem ha2, rfl, n3⟩
    obtain ⟨t', htS', htK', hadj'⟩ := adj2 _ ha2
    obtain ⟨σ₃, s3, b3, c3, d3⟩ := s2.attach' hS hconj hHK w2m n3 htS' htK' hadj' (by omega)
    have l3 := out_lt o3'
    have v2 : w2⁻¹ * v ∉ H := fun h => hvo U σ hσ hv w2 n2 (by simpa using H.inv_mem h)
    have bv3 := d3 v (Or.inl (Or.inl hv)) v2
    refine ⟨_, σ₃, s3, fun x hx => Or.inl (Or.inl (Or.inl hx)), by omega, ?_, ?_⟩
    · intro y hy h
      exact (d3 y (Or.inl (Or.inl hy)) fun h' => n2 ((hσ.mem_iff h').2 hy)).trans (old2 y hy h)
    · rintro y (hy | hy) hyU
      · by_cases hyw : w2⁻¹ * y ∈ H
        · rw [← bad_congr hyw]; omega
        · exact (d3 y hy hyw).trans (new2 y hy hyU)
      · rw [← bad_congr (show w3⁻¹ * y ∈ H from hy)]; omega
  obtain ⟨U', σ', g1, g2, g3, g4, g5⟩ :=
    State.direct hS hconj hHK hs hsK _ U₃ σ₃ s3 (u3 hv) rfl bv
  refine ⟨U', σ', g1, u3.trans g2, g3, fun y hy h => (g4 y (u3 hy) h).trans (bo y hy h), ?_⟩
  intro y hy hyU
  have hvy := hvo U σ hσ hv y hyU
  by_cases h : y ∈ U₃
  · exact (g4 y h hvy).trans (bn y h hyU)
  · exact (g5 y hy h).trans (by norm_num)

/-- A tour of `H` extends to a tour of the subgroup generated by `H` and `s ∈ S`. -/
lemma Tour.extend (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    {τ : Perm G} (hτ : Tour S (H : Set G) τ) (hn : 3 ≤ Nat.card H) {s : G} (hs : s ∈ S) :
    ∃ σ, Tour S ((H ⊔ Subgroup.zpowers s : Subgroup G) : Set G) σ := by
  let K := H ⊔ Subgroup.zpowers s
  have hHK : H ≤ K := le_sup_left
  have hsK : s ∈ K := (le_sup_right : _ ≤ H ⊔ _) (Subgroup.mem_zpowers s)
  let P : Set (Set G) := {U | (1 : G) ∈ U ∧ ∃ σ, State S H K U σ ∧
    ∀ y ∈ U, bad S H σ y ≤ 2 ∨ ∀ u ∈ H, y * u * s ∈ U}
  have hP : (H : Set G) ∈ P := by
    refine ⟨H.one_mem, τ, ⟨hτ, fun x hx h hh => H.mul_mem hx hh, hHK⟩, fun y hy => Or.inl ?_⟩
    have : {z | y⁻¹ * z ∈ H ∧ z⁻¹ * τ z ∉ Lab S H} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hz
      exact ⟨τ, hτ, z, (H.mul_mem_cancel_left (H.inv_mem hy)).1 hz, by simp⟩
    rw [bad, this, Set.ncard_empty]; omega
  obtain ⟨U, ⟨h1, σ, hσ, hU⟩, hmax⟩ := (Set.toFinite P).exists_maximal ⟨_, hP⟩
  have hcl : ∀ y ∈ U, ∀ u ∈ H, y * u * s ∈ U := by
    intro v hv
    rcases hU v hv with hb | h
    swap
    · exact h
    obtain ⟨U', σ', g1, g2, g3, g4, g5⟩ := hσ.close hS hconj hHK hτ hn hs hsK hv hb
    have hU' : U' ∈ P := by
      refine ⟨g2 h1, σ', g1, fun y hy => ?_⟩
      by_cases hyU : y ∈ U
      · by_cases hvy : v⁻¹ * y ∈ H
        · right
          intro u hu
          have := g3 _ (H.mul_mem hvy hu)
          convert this using 1; group
        · rcases hU y hyU with h | h
          · exact Or.inl ((g4 y hyU hvy).trans h)
          · exact Or.inr fun u hu => g2 (h u hu)
      · exact Or.inl (g5 y hy hyU)
    have : U' ⊆ U := hmax hU' g2
    exact fun u hu => this (g3 u hu)
  have hUK : U = (K : Set G) := by
    apply Set.Subset.antisymm hσ.sub
    have hz : ∀ n : ℕ, ∀ y ∈ U, y * s ^ n ∈ U := by
      intro n
      induction n with
      | zero => intro y hy; simpa using hy
      | succ n ih =>
        intro y hy
        have := hcl _ (ih y hy) 1 H.one_mem
        rwa [mul_one, mul_assoc, ← pow_succ] at this
    have hK : ∀ k ∈ K, ∀ y ∈ U, y * k ∈ U := by
      intro k hk
      have hk' : k ∈ Subgroup.closure ((H : Set G) ∪ {s}) := by
        rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure]; exact hk
      induction hk' using Subgroup.closure_induction with
      | mem x hx =>
        intro y hy
        rcases hx with hx | hx
        · exact hσ.cos y hy x hx
        · rw [Set.mem_singleton_iff] at hx
          subst hx; simpa using hz 1 y hy
      | one => intro y hy; simpa using hy
      | mul a b ha hb iha ihb => 
        intro y hy
        have ha' : a ∈ K := by
          rwa [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure] at ha
        have hb' : b ∈ K := by
          rwa [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure] at hb
        rw [← mul_assoc]; exact ihb hb' _ (iha ha' y hy)
      | inv a ha iha =>
        intro y hy
        have ha' : a ∈ K := by
          rwa [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure] at ha
        have hpow : ∀ n : ℕ, ∀ y ∈ U, y * a ^ n ∈ U := by
          intro n
          induction n with
          | zero => intro y hy; simpa using hy
          | succ n ih => intro y hy; rw [pow_succ, ← mul_assoc]; exact iha ha' _ (ih y hy)
        obtain ⟨n, hn'⟩ := (isOfFinOrder_of_finite a).mem_powers_iff_mem_zpowers.2
          (Subgroup.inv_mem _ (Subgroup.mem_zpowers a))
        simp only at hn'
        rw [← hn']; exact hpow n y hy
    intro k hk
    simpa using hK k hk 1 h1
  exact ⟨σ, by rw [← hUK]; exact hσ.tour⟩

end glue

/-- A subset closed under a permutation that acts transitively on it, as a tour. -/
lemma tour_of_maps [Finite G] {S A : Set G} (f : G → G) (hinj : Set.InjOn f A)
    (hm : ∀ x ∈ A, f x ∈ A) (harc : ∀ x ∈ A, x⁻¹ * f x ∈ S) (x₀ : G) (h₀ : x₀ ∈ A)
    (hall : ∀ y ∈ A, ∃ i : ℕ, f^[i] x₀ = y) : ∃ σ, Tour S A σ := by
  classical
  let g : G → G := fun x => if x ∈ A then f x else x
  have g1 : ∀ x ∈ A, g x = f x := fun x hx => by simp [g, hx]
  have g2 : ∀ x, x ∉ A → g x = x := fun x hx => by simp [g, hx]
  have hg : Function.Injective g := by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [g1 x hx, g1 y hy] at hxy; exact hinj hx hy hxy
    · rw [g1 x hx, g2 y hy] at hxy; exact absurd (hxy ▸ hm x hx) hy
    · rw [g2 x hx, g1 y hy] at hxy; exact absurd (hxy ▸ hm y hy) hx
    · rwa [g2 x hx, g2 y hy] at hxy
  let σ : Perm G := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)
  have hσ : ∀ x, σ x = g x := fun _ => rfl
  have hpow : ∀ i : ℕ, (σ ^ i) x₀ = f^[i] x₀ ∧ f^[i] x₀ ∈ A := by
    intro i
    induction i with
    | zero => exact ⟨rfl, h₀⟩
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply, ih.1, Function.iterate_succ_apply', hσ, g1 _ ih.2]
      exact ⟨rfl, hm _ ih.2⟩
  have hr : ∀ y ∈ A, σ.SameCycle x₀ y := by
    intro y hy
    obtain ⟨i, hi⟩ := hall y hy
    exact ⟨i, by rw [zpow_natCast, (hpow i).1, hi]⟩
  refine ⟨σ, g2, fun x hx => by rw [hσ, g1 x hx]; exact harc x hx, fun x hx y => ?_⟩
  refine ⟨fun hy => (hr x hx).symm.trans (hr y hy), fun hxy => ?_⟩
  by_contra hy
  obtain ⟨i, hi⟩ := hxy.symm
  rw [Function.IsFixedPt.perm_zpow (show σ y = y from g2 y hy) i] at hi
  exact hy (hi ▸ hx)

/-- A cyclic group. -/
lemma tour_zpowers [Finite G] {S : Set G} {s : G} (hs : s ∈ S) :
    ∃ σ, Tour S (Subgroup.zpowers s : Set G) σ := by
  refine tour_of_maps (fun x => x * s) (fun x _ y _ h => mul_right_cancel h)
    (fun x hx => Subgroup.mul_mem _ hx (Subgroup.mem_zpowers s))
    (fun x _ => by simpa using hs) 1 (Subgroup.one_mem _) fun y hy => ?_
  obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite s).mem_powers_iff_mem_zpowers.2 hy
  refine ⟨n, ?_⟩
  rw [← hn]
  clear hn hy
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [pow_succ]

/-- A group generated by two involutions. -/
lemma tour_two [Finite G] {S : Set G} {a b : G} (ha : a ∈ S) (hb : b ∈ S) (ha1 : a ≠ 1)
    (hb1 : b ≠ 1) (hab : a ≠ b) (ha2 : a * a = 1) (hb2 : b * b = 1) :
    ∃ H : Subgroup G, 3 ≤ Nat.card H ∧ ∃ σ, Tour S (H : Set G) σ := by
  classical
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  let P := Subgroup.zpowers (a * b)
  have hcP : a * b ∈ P := Subgroup.mem_zpowers _
  have haP : a ∉ P := by
    intro h
    have hbP : b ∈ P := by
      have := P.mul_mem (P.inv_mem h) hcP
      simpa using this
    obtain ⟨m, hm⟩ := h
    obtain ⟨n, hn⟩ := hbP
    simp only at hm hn
    have hcomm : a * b = b * a := by
      have h := (Commute.refl (a * b)).zpow_zpow m n
      rw [hm, hn] at h; exact h
    have hc2 : (a * b) * (a * b) = 1 := by
      calc a * b * (a * b) = a * b * (b * a) := by rw [← hcomm]
        _ = a * (b * b) * a := by group
        _ = 1 := by rw [hb2, mul_one, ha2]
    have key : ∀ m : ℤ, (a * b) ^ m = 1 ∨ (a * b) ^ m = a * b := by
      intro m
      have h2 : (a * b) ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hc2
      rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
      · left; rw [zpow_mul, h2, one_zpow]
      · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    rcases key m with h | h
    · exact ha1 (hm.symm.trans h)
    · exact hb1 (by simpa using hm.symm.trans h)
  -- conjugation by `a` inverts `a * b`
  have hflip : ∀ x ∈ P, a * x * a ∈ P := by
    rintro _ ⟨n, rfl⟩
    have h1 : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
      rw [mul_inv_rev, hai, hbi, ← mul_assoc, ha2, one_mul]
    have h2 : a * (a * b) ^ n * a = ((a * b)⁻¹) ^ n := by
      rw [← h1, conj_zpow, hai]
    simp only [h2]
    exact P.zpow_mem (P.inv_mem hcP) n
  have hPa : ∀ x y, x ∈ P → y * a ∈ P → x * y * a ∈ P := fun x y hx hy => by
    rw [mul_assoc]; exact P.mul_mem hx hy
  let H : Subgroup G :=
    { carrier := {x | x ∈ P ∨ x * a ∈ P}
      one_mem' := Or.inl P.one_mem
      mul_mem' := by
        rintro x y (hx | hx) (hy | hy)
        · exact Or.inl (P.mul_mem hx hy)
        · exact Or.inr (hPa x y hx hy)
        · right
          have := P.mul_mem hx (hflip y hy)
          have e : x * a * (a * y * a) = x * (a * a) * y * a := by group
          rwa [e, ha2, mul_one] at this
        · left
          have := P.mul_mem hx (hflip _ hy)
          have e : x * a * (a * (y * a) * a) = x * (a * a) * y * (a * a) := by group
          rwa [e, ha2, mul_one, mul_one] at this
      inv_mem' := by
        rintro x (hx | hx)
        · exact Or.inl (P.inv_mem hx)
        · right
          have := hflip _ (P.inv_mem hx)
          have e : a * (x * a)⁻¹ * a = a * a⁻¹ * x⁻¹ * a := by group
          rwa [e, mul_inv_cancel, one_mul] at this }
  have hH : ∀ x, x ∈ H ↔ x ∈ P ∨ x * a ∈ P := fun _ => Iff.rfl
  have haH : a ∈ H := (hH a).2 (Or.inr (by rw [ha2]; exact P.one_mem))
  have hbH : b ∈ H := by
    have := H.mul_mem haH ((hH _).2 (Or.inl hcP))
    rwa [← mul_assoc, ha2, one_mul] at this
  refine ⟨H, ?_, ?_⟩
  · have h1 : ({1, a, b} : Set G).ncard = 3 := by
      rw [Set.ncard_eq_three]
      exact ⟨1, a, b, ha1.symm, hb1.symm, hab, rfl⟩
    rw [← h1]
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    rintro x (rfl | rfl | rfl)
    exacts [H.one_mem, haH, hbH]
  · have hex : ∀ x ∈ P, x * a ∉ P := fun x hx h => haP ((P.mul_mem_cancel_left hx).1 h)
    let f : G → G := fun x => if x ∈ P then x * a else x * b
    have f1 : ∀ x ∈ P, f x = x * a := fun x hx => by simp [f, hx]
    have f2 : ∀ x, x ∉ P → f x = x * b := fun x hx => by simp [f, hx]
    have f3 : ∀ x ∈ H, x ∉ P → x * b ∈ P := by
      intro x hx hxP
      have h1 := ((hH x).1 hx).resolve_left hxP
      have := P.mul_mem h1 hcP
      have e : x * a * (a * b) = x * (a * a) * b := by group
      rwa [e, ha2, mul_one] at this
    refine tour_of_maps f ?_ ?_ ?_ 1 H.one_mem ?_
    · intro x hx y hy hxy
      by_cases h1 : x ∈ P <;> by_cases h2 : y ∈ P
      · rw [f1 x h1, f1 y h2] at hxy; exact mul_right_cancel hxy
      · rw [f1 x h1, f2 y h2] at hxy; exact absurd (hxy ▸ f3 y hy h2) (hex x h1)
      · rw [f2 x h1, f1 y h2] at hxy; exact absurd (hxy ▸ f3 x hx h1) (hex y h2)
      · rw [f2 x h1, f2 y h2] at hxy; exact mul_right_cancel hxy
    · intro x hx
      by_cases h : x ∈ P
      · rw [f1 x h]; exact H.mul_mem hx haH
      · rw [f2 x h]; exact H.mul_mem hx hbH
    · intro x hx
      by_cases h : x ∈ P
      · rw [f1 x h, inv_mul_cancel_left]; exact ha
      · rw [f2 x h, inv_mul_cancel_left]; exact hb
    · have key : ∀ n : ℕ, f^[2 * n] 1 = (a * b) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hp : (a * b) ^ n ∈ P := P.pow_mem hcP n
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, f1 _ hp, f2 _ (hex _ hp), pow_succ, mul_assoc]
      have hpw : ∀ x ∈ P, ∃ n : ℕ, (a * b) ^ n = x := fun x hx =>
        (isOfFinOrder_of_finite (a * b)).mem_powers_iff_mem_zpowers.2 hx
      intro y hy
      rcases (hH y).1 hy with h | h
      · obtain ⟨n, hn⟩ := hpw y h
        exact ⟨2 * n, by rw [key, hn]⟩
      · obtain ⟨n, hn⟩ := hpw _ h
        refine ⟨2 * n + 1, ?_⟩
        rw [Function.iterate_succ_apply', key, hn, f1 _ h, mul_assoc, ha2, mul_one]

/-- **Theorem.** Every connected Cayley graph on at least three vertices of a finite group, whose
connection set is closed under conjugation, has a Hamilton cycle. -/
theorem isHamiltonian_of_conj {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (h3 : 3 ≤ Fintype.card G) (S : Set G) (hgen : Subgroup.closure S = ⊤)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) : (SimpleGraph.mulCayley S).IsHamiltonian := by
  -- pass to `S ∪ S⁻¹`
  have hU : SimpleGraph.mulCayley (S ∪ S⁻¹) = SimpleGraph.mulCayley S := by
    ext x y
    simp only [SimpleGraph.mulCayley_adj, Set.mem_union, Set.mem_inv, mul_inv_rev, inv_inv]
    tauto
  rw [← hU]
  apply isHamiltonian_of_cyc h3
  set T := S ∪ S⁻¹ with hT
  have hTi : ∀ s ∈ T, s⁻¹ ∈ T := by
    rintro s (hs | hs)
    · exact Or.inr (by simpa using hs)
    · exact Or.inl hs
  have hTc : ∀ g : G, ∀ s ∈ T, g * s * g⁻¹ ∈ T := by
    rintro g s (hs | hs)
    · exact Or.inl (hconj g s hs)
    · right
      have := hconj g _ hs
      simpa [mul_assoc] using this
  have hTg : Subgroup.closure T = ⊤ := by
    rw [eq_top_iff, ← hgen]; exact Subgroup.closure_mono Set.subset_union_left
  let P : Set (Subgroup G) := {H | 3 ≤ Nat.card H ∧ ∃ σ, Tour T (H : Set G) σ}
  have hP : P.Nonempty := by
    by_cases hord : ∃ s ∈ T, 3 ≤ orderOf s
    · obtain ⟨s, hs, h⟩ := hord
      exact ⟨Subgroup.zpowers s, by rwa [Nat.card_zpowers], tour_zpowers hs⟩
    push Not at hord
    have hinv : ∀ s ∈ T, s * s = 1 := by
      intro s hs
      have h1 := hord s hs
      have h2 := orderOf_pos s
      have : orderOf s ∣ 2 := by
        have : orderOf s = 1 ∨ orderOf s = 2 := by omega
        rcases this with h | h <;> simp [h]
      rw [← pow_two]; exact orderOf_dvd_iff_pow_eq_one.1 this
    obtain ⟨a, ha, ha1⟩ : ∃ a ∈ T, a ≠ 1 := by
      by_contra hc
      push Not at hc
      have h1 : Subgroup.closure T = ⊥ := Subgroup.closure_eq_bot_iff.2 fun s hs => hc s hs
      have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      exact bot_ne_top (h1.symm.trans hTg)
    obtain ⟨b, hb, hb1, hab⟩ : ∃ b ∈ T, b ≠ 1 ∧ a ≠ b := by
      by_contra hc
      push Not at hc
      have h1 : Subgroup.closure T ≤ Subgroup.zpowers a := by
        rw [Subgroup.closure_le]
        intro s hs
        by_cases h : s = 1
        · rw [h]; exact Subgroup.one_mem _
        · rw [← hc s hs h]; exact Subgroup.mem_zpowers a
      rw [hTg, top_le_iff] at h1
      have h2 : Nat.card (Subgroup.zpowers a) = orderOf a := Nat.card_zpowers a
      rw [h1, Subgroup.card_top, Nat.card_eq_fintype_card] at h2
      have := hord a ha
      omega
    obtain ⟨H, h1, h2⟩ := tour_two ha hb ha1 hb1 hab (hinv a ha) (hinv b hb)
    exact ⟨H, h1, h2⟩
  obtain ⟨H, ⟨hn, τ, hτ⟩, hmax⟩ := (Set.toFinite P).exists_maximal hP
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← hTg, Subgroup.closure_le]
    intro s hs
    obtain ⟨σ, hσ⟩ := hτ.extend hTi hTc hn hs
    have hle : H ≤ H ⊔ Subgroup.zpowers s := le_sup_left
    have hmem : H ⊔ Subgroup.zpowers s ∈ P :=
      ⟨hn.trans (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hle)), σ, hσ⟩
    exact hmax hmem hle ((le_sup_right : _ ≤ H ⊔ _) (Subgroup.mem_zpowers s))
  subst htop
  exact ⟨τ, fun x => hτ.arc x trivial, fun x y => (hτ.one x trivial y).1 trivial⟩

end NormalCayley

#print axioms NormalCayley.isHamiltonian_of_conj
