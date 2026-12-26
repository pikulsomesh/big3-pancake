import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Peeling.Blocks

/-!
# Cayley graphs, one subgroup at a time
-/

namespace Peeling

open SimpleGraph

universe u

variable {G : Type u} [Group G]

/-- The edges of the Cayley graph: `x` is joined to `x * s` for `s ∈ S`. -/
def Arc (S : Set G) (x y : G) : Prop := x⁻¹ * y ∈ S

/-- The part of the Cayley graph on the subgroup `K` is Hamilton-connected. -/
def Connected (S : Set G) (K : Subgroup G) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → HamPath (Arc S) K u v

/-- The part of the Cayley graph on `K` is Hamilton-laceable for the 2-colouring `χ`. -/
def Laceable (S : Set G) (χ : G →* ℤˣ) (K : Subgroup G) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, χ u ≠ χ v → HamPath (Arc S) K u v

/-- `m` runs over the elements of `H` for which `m * s` stays in the coset `s H`. -/
def overlap (H : Subgroup G) (s : G) : Set G := {m | m ∈ H ∧ s⁻¹ * m * s ∈ H}

/-- The graph on the cosets of `H`: two cosets are joined if an edge of the Cayley graph joins them. -/
def cosetGraph (S : Set G) (H : Subgroup G) : SimpleGraph (G ⧸ H) :=
  SimpleGraph.fromRel fun q q' => ∃ g : G, ∃ s ∈ S, (g : G ⧸ H) = q ∧ ((g * s : G) : G ⧸ H) = q'

section general

variable {S : Set G} {H K : Subgroup G} {OK : G → G → Prop}

lemma good_of (hmul : ∀ g u v, OK u v → OK (g * u) (g * v))
    (h : ∀ u ∈ H, ∀ v ∈ H, OK u v → HamPath (Arc S) H u v) (q : G ⧸ H) :
    Good (Arc S) (QuotientGroup.mk : G → G ⧸ H) OK q := by
  rintro u v rfl hv ho
  have hv' : u⁻¹ * v ∈ H := QuotientGroup.eq.1 hv.symm
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := h 1 H.one_mem _ hv' (by simpa using hmul u⁻¹ u v ho)
  refine ⟨l.map (u * ·), h1.map (mul_right_injective u), ?_, ?_, ?_, ?_⟩
  · refine (List.isChain_map _).2 (h2.imp fun x y hxy => ?_)
    simpa [Arc, mul_assoc] using hxy
  · simp [List.head?_map, h3]
  · simp [List.getLast?_map, h4]
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have : a ∈ H := (h5 a).1 ha
      change ((u * a : G) : G ⧸ H) = u
      exact (QuotientGroup.eq.2 (by simpa using this)).symm
    · intro hx
      have : u⁻¹ * x ∈ H := QuotientGroup.eq.1 (Eq.symm hx)
      exact ⟨u⁻¹ * x, (h5 _).2 this, by simp⟩

/-- Condition for leaving a coset along `s` with free choice of the ends. -/
def Free (H : Subgroup G) (OK : G → G → Prop) (s : G) : Prop :=
  ∀ u v, OK u v → ∃ m ∈ H, s⁻¹ * m * s ∈ H ∧ OK u m ∧ OK (m * s) v

lemma link_of (hmul : ∀ g u v, OK u v → OK (g * u) (g * v)) {g s : G} (hs : s ∈ S)
    (hf : Free H OK s) :
    Link (Arc S) (QuotientGroup.mk : G → G ⧸ H) OK (g : G ⧸ H) ((g * s : G) : G ⧸ H) := by
  intro u v _ ho
  obtain ⟨m, h1, h2, h3, h4⟩ := hf _ _ (hmul g⁻¹ u v ho)
  refine ⟨g * m, g * m * s, ?_, ?_, ?_, ?_, ?_⟩
  · exact (QuotientGroup.eq.2 (by simpa using h1)).symm
  · refine (QuotientGroup.eq.2 ?_).symm
    simpa [mul_assoc] using h2
  · have e : (g * m)⁻¹ * (g * m * s) = s := by group
    change (g * m)⁻¹ * (g * m * s) ∈ S
    rw [e]; exact hs
  · simpa using hmul g _ _ h3
  · simpa [mul_assoc] using hmul g _ _ h4

variable [Fintype G]

/-- One step up, from `H` to `K`, when `S` meets every double coset of `H` in `K` outside `H`. -/
theorem step (hHK : H ≤ K) (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hmul : ∀ g u v, OK u v → OK (g * u) (g * v)) (hne : ∀ u v, OK u v → u ≠ v)
    (hopen : ∀ x y s t, x ≠ y → x⁻¹ * y ∈ S → s ∈ S → t ∈ S →
      ((x * s)⁻¹ * (y * t) ∉ H ∨ s = t) → OK (x * s) (y * t))
    (hfree : ∀ s ∈ S, s ∈ K → s ∉ H → Free H OK s)
    (hdouble : ∀ g ∈ K, g ∉ H → ∃ h ∈ H, ∃ s ∈ S, ∃ k ∈ H, g = h * s * k)
    (h : ∀ u ∈ H, ∀ v ∈ H, OK u v → HamPath (Arc S) H u v) :
    ∀ u ∈ K, ∀ v ∈ K, OK u v → HamPath (Arc S) K u v := by
  classical
  let π : G → G ⧸ H := QuotientGroup.mk
  let bs : List (G ⧸ H) := (Finset.univ.filter fun q => ∃ g ∈ K, π g = q).toList
  have hbs : ∀ x, π x ∈ bs ↔ x ∈ K := by
    intro x
    simp only [bs, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, hg, he⟩
      have : g⁻¹ * x ∈ H := QuotientGroup.eq.1 he
      simpa using K.mul_mem hg (hHK this)
    · intro hx; exact ⟨x, hx, rfl⟩
  -- an edge between any two blocks
  have hedge : ∀ x y, x ∈ K → y ∈ K → π x ≠ π y →
      ∃ h ∈ H, ∃ s ∈ S, s ∈ K ∧ s ∉ H ∧ π (x * h * s) = π y := by
    intro x y hx hy hxy
    have hg : x⁻¹ * y ∉ H := fun hh => hxy (QuotientGroup.eq.2 hh)
    have hgK : x⁻¹ * y ∈ K := K.mul_mem (K.inv_mem hx) hy
    obtain ⟨a, ha, s, hs, k, hk, he⟩ := hdouble _ hgK hg
    have hsK : s ∈ K := by
      have : s = a⁻¹ * (x⁻¹ * y) * k⁻¹ := by rw [he]; group
      rw [this]
      exact K.mul_mem (K.mul_mem (K.inv_mem (hHK ha)) hgK) (K.inv_mem (hHK hk))
    have hsH : s ∉ H := fun hh => hg (he ▸ H.mul_mem (H.mul_mem ha hh) hk)
    refine ⟨a, ha, s, hs, hsK, hsH, QuotientGroup.eq.2 ?_⟩
    have : (x * a * s)⁻¹ * y = k := by
      have : y = x * (a * s * k) := by rw [← he]; group
      rw [this]; group
    rw [this]; exact hk
  intro u hu v hv huv
  have main := join (R := Arc S) (π := π) (OK := OK) (bs := bs) (Finset.nodup_toList _)
    (fun q _ => good_of hmul h q) ?_ ?_ hne ((hbs u).2 hu) ((hbs v).2 hv) huv
  · convert main using 1
    ext x; exact (hbs x).symm
  · -- links
    intro q hq q' hq' hqq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q'
    obtain ⟨a, ha, s, hs, hsK, hsH, he⟩ := hedge x y ((hbs x).1 hq) ((hbs y).1 hq') hqq
    have e1 : π x = π (x * a) := QuotientGroup.eq.2 (by simpa using ha)
    have := link_of (S := S) hmul (g := x * a) hs (hfree s hs hsK hsH)
    change Link (Arc S) π OK (π x) (π y)
    rw [e1, ← he]; exact this
  · -- opening a block
    intro q hq ⟨r, hr, hrq⟩ l h1 h2 h3 h4
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨r₀, rfl⟩ := QuotientGroup.mk_surjective r
    have hx₀ := (hbs x₀).1 hq
    obtain ⟨_, _, s₀, hs₀, hs₀K, hs₀H, _⟩ := hedge x₀ r₀ hx₀ ((hbs r₀).1 hr) (Ne.symm hrq)
    have hlK : ∀ x ∈ l, x ∈ K := fun x hx => (hbs x).1 (by
      have : π x = π x₀ := (h3 x).1 hx
      rw [this]; exact hq)
    have hout : ∀ x ∈ l, ∀ s, s ∉ H → π (x * s) ≠ π x₀ := by
      intro x hx s hs he
      have he' : π (x * s) = π x := he.trans ((h3 x).1 hx).symm
      have : (x * s)⁻¹ * x ∈ H := QuotientGroup.eq.1 he'
      exact hs (by simpa using H.inv_mem this)
    let N : G → G ⧸ H → Prop := fun x a => a ∈ bs ∧ a ≠ π x₀ ∧ ∃ s ∈ S, π (x * s) = a
    have hN : ∀ x ∈ l, ∃ a, N x a := fun x hx =>
      ⟨π (x * s₀), (hbs _).2 (K.mul_mem (hlK x hx) hs₀K), hout x hx s₀ hs₀H, s₀, hs₀, rfl⟩
    have hadj : ∀ l₁ x y l₂, l = l₁ ++ x :: y :: l₂ → x ≠ y ∧ x⁻¹ * y ∈ S := by
      rintro l₁ x y l₂ rfl
      have a := (List.nodup_append.1 h1).2.1
      have b := (List.isChain_append.1 h2).2.1
      rw [List.isChain_cons_cons] at b
      exact ⟨fun e => by subst e; simp at a, b.1⟩
    rcases exists_open (N := N) l h4 hN with
      ⟨l₁, x, y, l₂, a, b, e, ⟨p1, p2, s, hs, p3⟩, ⟨q1, q2, t, ht, q3⟩, hab⟩ | ⟨a, ha⟩
    · obtain ⟨hxy, hxyS⟩ := hadj _ _ _ _ e
      refine ⟨l₁, x, y, l₂, e, x * s, y * t, by simpa [Arc] using hs, by simpa [Arc] using hinv t ht,
        hopen x y s t hxy hxyS hs ht (Or.inl fun hh => hab ?_), p3 ▸ p1, q3 ▸ q1, p3 ▸ p2, q3 ▸ q2,
        Or.inl (by rw [p3, q3]; exact hab)⟩
      rw [← p3, ← q3]; exact QuotientGroup.eq.2 hh
    · obtain ⟨x, y, t, rfl⟩ : ∃ x y t, l = x :: y :: t := by
        rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
        · simp at h4
        · simp at h4
        · exact ⟨x, y, t, rfl⟩
      obtain ⟨hxy, hxyS⟩ := hadj [] x y t rfl
      have hxm : x ∈ x :: y :: t := by simp
      have hym : y ∈ x :: y :: t := by simp
      refine ⟨[], x, y, t, rfl, x * s₀, y * s₀, by simpa [Arc] using hs₀,
        by simpa [Arc] using hinv _ hs₀, hopen x y s₀ s₀ hxy hxyS hs₀ hs₀ (Or.inr rfl),
        (hbs _).2 (K.mul_mem (hlK x hxm) hs₀K), (hbs _).2 (K.mul_mem (hlK y hym) hs₀K),
        hout x hxm _ hs₀H, hout y hym _ hs₀H, Or.inr ?_⟩
      intro r hr hrq
      obtain ⟨r₁, rfl⟩ := QuotientGroup.mk_surjective r
      obtain ⟨b, hb, s, hs, hsK, hsH, he⟩ := hedge x₀ r₁ hx₀ ((hbs r₁).1 hr) (Ne.symm hrq)
      have hz : x₀ * b ∈ x :: y :: t :=
        (h3 _).2 (QuotientGroup.eq.2 (by simpa using hb)).symm
      have e1 : π r₁ = a := (ha _ hz _).1 ⟨hr, hrq, s, hs, he⟩
      have e2 : π (x * s₀) = a := (ha _ hxm _).1
        ⟨(hbs _).2 (K.mul_mem (hlK x hxm) hs₀K), hout x hxm _ hs₀H, s₀, hs₀, rfl⟩
      exact e1.trans e2.symm

end general

/-! ### Overlaps give free choice -/

lemma free_ne [Finite G] {H : Subgroup G} {s : G} (h : 3 ≤ Nat.card (overlap H s)) :
    Free H (fun u v : G => u ≠ v) s := by
  classical
  intro u v _
  by_contra hc
  push Not at hc
  have hsub : overlap H s ⊆ {u, v * s⁻¹} := by
    rintro m ⟨h1, h2⟩
    by_cases hm : u = m
    · exact Or.inl hm.symm
    · right
      have := hc m h1 h2 hm
      change m = v * s⁻¹
      rw [← this]; group
  have h1 := Nat.card_mono (Set.toFinite _) hsub
  have h2 : Nat.card ({u, v * s⁻¹} : Set G) ≤ 2 := by
    rw [Nat.card_coe_set_eq]
    refine (Set.ncard_insert_le _ _).trans ?_
    rw [Set.ncard_singleton]
  omega

lemma units_ne {a b : ℤˣ} (h : a ≠ b) : b = -a := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp_all

lemma free_colour {H : Subgroup G} {s : G} {χ : G →* ℤˣ} (hs : χ s = -1)
    (h : ∃ m ∈ overlap H s, χ m = -1) : Free H (fun u v : G => χ u ≠ χ v) s := by
  intro u v huv
  have hv := units_ne huv
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := h
  rcases Int.units_eq_one_or (χ u) with hu | hu
  · refine ⟨m, h1, h2, ?_, ?_⟩ <;> beta_reduce
    · rw [hu, h3]; decide
    · rw [map_mul, h3, hs, hv, hu]; decide
  · refine ⟨1, H.one_mem, by simp, ?_, ?_⟩ <;> beta_reduce
    · rw [hu, map_one]; decide
    · rw [map_mul, map_one, hs, hv, hu]; decide

variable [Fintype G]

omit [Fintype G] in
/-- If `H` is transitive on the cosets other than `H` itself, that is, if `G` is 2-transitive on the
cosets, one `s ∉ H` meets the only double coset outside `H`. -/
theorem double_of_two_transitive {S : Set G} {H : Subgroup G}
    (h2 : ∀ a b : G ⧸ H, a ≠ ((1 : G) : G ⧸ H) → b ≠ ((1 : G) : G ⧸ H) → ∃ h ∈ H, h • a = b)
    (hS : ∃ s ∈ S, s ∉ H) :
    ∀ g ∈ (⊤ : Subgroup G), g ∉ H → ∃ h ∈ H, ∃ s ∈ S, ∃ k ∈ H, g = h * s * k := by
  obtain ⟨s, hs, hsH⟩ := hS
  have ne : ∀ x : G, x ∉ H → (x : G ⧸ H) ≠ ((1 : G) : G ⧸ H) := fun x hx e =>
    hx (by simpa using H.inv_mem (QuotientGroup.eq.1 e))
  intro g _ hg
  obtain ⟨h, hh, e⟩ := h2 s g (ne s hsH) (ne g hg)
  have e' : ((h * s : G) : G ⧸ H) = g := e
  exact ⟨h, hh, s, hs, (h * s)⁻¹ * g, QuotientGroup.eq.1 e', by group⟩

/-- **Step for Hamilton-connected graphs.** -/
theorem Connected.step {S : Set G} {H K : Subgroup G} (hHK : H ≤ K) (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hover : ∀ s ∈ S, s ∈ K → s ∉ H → 3 ≤ Nat.card (overlap H s))
    (hdouble : ∀ g ∈ K, g ∉ H → ∃ h ∈ H, ∃ s ∈ S, ∃ k ∈ H, g = h * s * k)
    (h : Connected S H) : Connected S K := by
  refine Peeling.step (OK := fun u v => u ≠ v) hHK hinv ?_ (fun _ _ h => h) ?_
    (fun s h1 h2 h3 => free_ne (hover s h1 h2 h3)) hdouble h
  · intro g u v h; simpa using h
  · rintro x y s t hxy - - - (h | rfl) he
    · rw [he] at h; simp at h
    · exact hxy (mul_right_cancel he)

/-- **Step for Hamilton-laceable graphs.** -/
theorem Laceable.step {S : Set G} {χ : G →* ℤˣ} {H K : Subgroup G} (hHK : H ≤ K)
    (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hodd : ∀ s ∈ S, χ s = -1)
    (hover : ∀ s ∈ S, s ∈ K → s ∉ H → ∃ m ∈ overlap H s, χ m = -1)
    (hdouble : ∀ g ∈ K, g ∉ H → ∃ h ∈ H, ∃ s ∈ S, ∃ k ∈ H, g = h * s * k)
    (h : Laceable S χ H) : Laceable S χ K := by
  refine Peeling.step (OK := fun u v => χ u ≠ χ v) hHK hinv ?_ (fun _ _ h e => h (by rw [e])) ?_
    (fun s h1 h2 h3 => free_colour (hodd s h1) (hover s h1 h2 h3)) hdouble h
  · intro g u v h; simpa using h
  · intro x y s t _ hxy hs ht _
    have h1 : χ y = χ x * -1 := by
      have := hodd _ hxy
      rw [map_mul, map_inv] at this
      rw [← this, mul_inv_cancel_left]
    simp only [map_mul, hodd _ hs, hodd _ ht, h1]
    rcases Int.units_eq_one_or (χ x) with h | h <;> rw [h] <;> decide

/-! ### From paths to Hamilton cycles -/

omit [Group G] in
lemma isHamiltonian_of_list [DecidableEq G] {Γ : SimpleGraph G} (h3 : 3 ≤ Fintype.card G)
    {l : List G} (h1 : l.Nodup) (h2 : l.IsChain Γ.Adj) (hall : ∀ x, x ∈ l) {u v : G}
    (hu : l.head? = some u) (hv : l.getLast? = some v) (hvu : Γ.Adj v u) : Γ.IsHamiltonian := by
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained h3]
  have hlen : l.length = Fintype.card G := by
    rw [← List.toFinset_card_of_nodup h1, ← Finset.card_univ]
    congr 1; ext x; simp [hall]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card G = m + 2 := ⟨Fintype.card G - 2, by omega⟩
  rw [hm] at hlen ⊢
  let f : Fin (m + 2) → G := fun i => l[(i : ℕ)]'(by omega)
  have hsucc : ∀ i : Fin (m + 2), Γ.Adj (f i) (f (i + 1)) := by
    intro i
    by_cases hi : (i : ℕ) + 1 < m + 2
    · have e : ((i + 1 : Fin (m + 2)) : ℕ) = i + 1 := by
        rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hi]
      have := (List.isChain_iff_getElem.1 h2) i (by omega)
      simpa only [f, e] using this
    · have hi' : (i : ℕ) = m + 1 := by omega
      have e : ((i + 1 : Fin (m + 2)) : ℕ) = 0 := by
        rw [Fin.val_add, Fin.val_one, hi']; simp
      have a : f (i + 1) = u := by
        simp only [f, e]
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hu
        exact Option.some.inj hu
      have b : f i = v := by
        simp only [f, hi']
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hv
        simpa [hlen] using hv
      rw [a, b]; exact hvu
  refine ⟨⟨⟨f, ?_⟩, fun i j hij => ?_⟩⟩
  · intro i j hij
    rw [SimpleGraph.cycleGraph_adj] at hij
    rcases hij with h | h
    · obtain rfl : i = j + 1 := by rw [← h]; abel
      exact (hsucc _).symm
    · obtain rfl : j = i + 1 := by rw [← h]; abel
      exact hsucc _
  · exact Fin.ext ((List.Nodup.getElem_inj_iff h1).1 hij)

lemma isHamiltonian_of_hamPath [DecidableEq G] {S : Set G} (h3 : 3 ≤ Fintype.card G) {u v : G}
    (h : HamPath (Arc S) Set.univ u v) (hne : u ≠ v) (hvu : Arc S v u) :
    (mulCayley S).IsHamiltonian := by
  obtain ⟨l, h1, h2, a, b, c⟩ := h
  refine isHamiltonian_of_list h3 h1 ?_ (fun x => (c x).2 trivial) a b
    ((mulCayley_adj _ _ _).2 ⟨hne.symm, Or.inl hvu⟩)
  have h1' : l.IsChain (· ≠ ·) := List.Pairwise.isChain h1
  rw [List.isChain_iff_getElem] at h1' h2 ⊢
  exact fun i hi => (mulCayley_adj _ _ _).2 ⟨h1' i hi, Or.inl (h2 i hi)⟩

theorem Connected.isHamiltonian [DecidableEq G] {S : Set G} (h3 : 3 ≤ Fintype.card G)
    (hS : ∃ s ∈ S, s ≠ 1) (h : Connected S ⊤) : (mulCayley S).IsHamiltonian := by
  obtain ⟨s, hs, h1⟩ := hS
  have := h s trivial 1 trivial h1
  exact isHamiltonian_of_hamPath h3 (by simpa using this) h1 (by simpa [Arc] using hs)

theorem Laceable.isHamiltonian [DecidableEq G] {S : Set G} {χ : G →* ℤˣ} (h3 : 3 ≤ Fintype.card G)
    (hS : ∃ s ∈ S, χ s = -1) (h : Laceable S χ ⊤) : (mulCayley S).IsHamiltonian := by
  obtain ⟨s, hs, h1⟩ := hS
  have := h s trivial 1 trivial (by rw [h1, map_one]; decide)
  refine isHamiltonian_of_hamPath h3 (by simpa using this) ?_ (by simpa [Arc] using hs)
  rintro rfl; rw [map_one] at h1; exact absurd h1 (by decide)

end Peeling
