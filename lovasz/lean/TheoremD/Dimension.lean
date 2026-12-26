import TheoremD.Counting

/-! The dimension bound for functions that are affine in `f₀` on every triple. -/

open Module Pointwise

namespace TheoremD

universe u

lemma finrank_le_of_separating {V : Type*} [Fintype V] (E : Submodule ℚ (V → ℚ)) (T : Finset V)
    (h : ∀ g ∈ E, (∀ x ∈ T, g x = 0) → g = 0) : finrank ℚ E ≤ T.card := by
  let L : E →ₗ[ℚ] (T → ℚ) := LinearMap.pi fun x => (LinearMap.proj (x : V)).comp E.subtype
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨g, hg⟩ h0
    exact Subtype.ext (h g hg fun x hx => congrFun h0 ⟨x, hx⟩)
  have := LinearMap.finrank_le_finrank_of_injective hL
  simpa using this

variable {G : Type u} [Group G] {a b r : G} {D : Subgroup G} [Fintype G]

open Classical in
/-- What `rank_bound_gen` needs about a contracted set `Z` with more than one point. Every point of
`Z` has a neighbour in `Z`, and no set `K ⊇ Z` has too many disjoint sets `C` around it whose
neighbours lie in `C ∪ K`. -/
structure Tight (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) : Prop where
  ne : Z.Nonempty
  nb : ∀ x ∈ Z, ∃ h : G, (h : G ⧸ D) = x ∧ ((h * a : G) : G ⧸ D) ∈ Z
  gap : ∀ (K : Finset (G ⧸ D)) (P : Finset (Finset (G ⧸ D))), Z ⊆ K → (∀ C ∈ P, C.Nonempty) →
    (∀ C ∈ P, ∀ x ∈ C, x ∉ K) → (∀ C ∈ P, ∀ C' ∈ P, ∀ x, x ∈ C → x ∈ C' → C = C') →
    (∀ C ∈ P, ∀ h : G, (h : G ⧸ D) ∈ C → ((h * a : G) : G ⧸ D) ∈ C ∨ ((h * a : G) : G ⧸ D) ∈ K) →
    2 * Nat.card D * P.card + (inner a b D K).card ≤ Nat.card D * K.card →
    P.card + Z.card ≤ K.card + 1

open Classical in
/-- The data left by the linear algebra: `E` consists of functions on points that are, on every
triple, affine in `f₀`; `Z` is one point, or a set as in `Tight`. -/
theorem Setting.rank_bound_gen (H : Setting a b r D) (f₀ : G ⧸ D → ℚ) (E : Submodule ℚ (G ⧸ D → ℚ))
    (hE : ∀ g ∈ E, ∀ h : G,
      (f₀ (h * a : G) - f₀ (h : G)) * (g (h * b * a : G) - g (h : G))
        = (f₀ (h * b * a : G) - f₀ (h : G)) * (g (h * a : G) - g (h : G)))
    (Z : Finset (G ⧸ D)) (hZE : ∀ g ∈ E, ∀ x ∈ Z, ∀ y ∈ Z, g x = g y) (hf₀ : f₀ ∈ E)
    (hZ : Z.card = 1 ∨ Tight a b D Z)
    (hnc : ¬ ∀ x y, f₀ x = f₀ y) :
    finrank ℚ E ≤ 2 ∨
      finrank ℚ E + (Finset.univ.image f₀).card + Z.card ≤ Fintype.card (G ⧸ D) + 3 := by
  set n := Nat.card D with hn
  have hnpos : 0 < n := Nat.card_pos
  -- `R`: points with a neighbour of the same `f₀`-value; the others are free
  let R : Finset (G ⧸ D) := Finset.univ.filter fun x =>
    ∃ h : G, (h : G ⧸ D) = x ∧ f₀ (h * a : G) = f₀ x
  have hR : ∀ x, x ∈ R ↔ ∃ h : G, (h : G ⧸ D) = x ∧ f₀ (h * a : G) = f₀ x := fun x => by simp [R]
  have hfree : ∀ h : G, (h : G ⧸ D) ∉ R → f₀ (h * a : G) - f₀ (h : G) ≠ 0 := fun h hh h0 =>
    hh ((hR _).2 ⟨h, rfl, sub_eq_zero.1 h0⟩)
  let Γ : SimpleGraph (G ⧸ D) :=
    { Adj := fun x y => x ∉ R ∧ y ∉ R ∧ ∃ h : G, (h : G ⧸ D) = x ∧ ((h * a : G) : G ⧸ D) = y
      symm := ⟨fun x y ⟨h1, h2, h, hx, hy⟩ => ⟨h2, h1, h * a, hy, by rw [H.aa, hx]⟩⟩
      loopless := ⟨fun x ⟨_, _, h, hx, hy⟩ => H.ne1 h (hx.trans hy.symm)⟩ }
  have hΓ : ∀ h : G, (h : G ⧸ D) ∉ R → ((h * a : G) : G ⧸ D) ∉ R →
      Γ.Adj (h : G ⧸ D) (h * a : G) := fun h h1 h2 => ⟨h1, h2, h, rfl, rfl⟩
  have hΓR : ∀ x y, Γ.Reachable x y → x ∉ R → y ∉ R := by
    intro x y ⟨w⟩ hx
    induction w with
    | nil => exact hx
    | cons hadj _ ih => exact ih hadj.2.1
  -- on each component, `g = lam * f₀ + mu`, also at the neighbours
  have hslope : ∀ g ∈ E, ∀ x, x ∉ R → ∃ lam mu : ℚ, ∀ y, Γ.Reachable x y →
      ∀ h : G, (h : G ⧸ D) = y → g y = lam * f₀ y + mu ∧
        g (h * a : G) = lam * f₀ (h * a : G) + mu := by
    intro g hg x hx
    obtain ⟨h₀, rfl⟩ := QuotientGroup.mk_surjective x
    set lam := (g (h₀ * a : G) - g (h₀ : G)) / (f₀ (h₀ * a : G) - f₀ (h₀ : G)) with hlam
    have P0 : g (h₀ * a : G) - g (h₀ : G) = lam * (f₀ (h₀ * a : G) - f₀ (h₀ : G)) := by
      rw [hlam, div_mul_cancel₀ _ (hfree h₀ hx)]
    have hpt : ∀ h h' : G, (h : G ⧸ D) ∉ R → (h : G ⧸ D) = h' →
        g (h * a : G) - g (h : G) = lam * (f₀ (h * a : G) - f₀ (h : G)) →
        g (h' * a : G) - g (h' : G) = lam * (f₀ (h' * a : G) - f₀ (h' : G)) := by
      intro h h' hh hhh hP
      refine (H.pt_ind (D := D) (fun k => (k : G ⧸ D) ∉ R ∧
        g (k * a : G) - g (k : G) = lam * (f₀ (k * a : G) - f₀ (k : G))) ?_ ?_ ⟨hh, hP⟩ hhh).2
      · intro k ⟨hk, hkP⟩
        rw [H.pb]
        refine ⟨hk, ?_⟩
        have h1 := hE g hg k
        rw [hkP] at h1
        exact mul_left_cancel₀ (hfree k hk) (by rw [h1]; ring)
      · intro k hk
        rw [H.pr, H.pra]; exact hk
    have hreach : ∀ x' y, Γ.Reachable x' y → x' ∉ R → (∀ h : G, (h : G ⧸ D) = x' →
        g (h * a : G) - g (h : G) = lam * (f₀ (h * a : G) - f₀ (h : G))) →
        g y - lam * f₀ y = g x' - lam * f₀ x' ∧ ∀ h : G, (h : G ⧸ D) = y →
        g (h * a : G) - g (h : G) = lam * (f₀ (h * a : G) - f₀ (h : G)) := by
      intro x' y ⟨w⟩
      induction w with
      | nil => exact fun _ h => ⟨rfl, h⟩
      | cons hadj _ ih =>
        intro hx' h
        obtain ⟨h1, h2, k, rfl, rfl⟩ := hadj
        have h3 := h k rfl
        obtain ⟨e1, e2⟩ := ih h2 fun k' hk' => hpt (k * a) k' h2 hk'.symm (by
          rw [H.aa]; linarith)
        exact ⟨by rw [e1]; linarith, e2⟩
    refine ⟨lam, g (h₀ : G) - lam * f₀ (h₀ : G), fun y hy h hh => ?_⟩
    obtain ⟨e1, e2⟩ := hreach _ y hy hx fun h hh => hpt h₀ h hx hh.symm P0
    have e3 := e2 h hh
    rw [hh] at e3
    constructor <;> linarith
  -- if every point is free, two values determine `g`
  by_cases hRe : R = ∅
  · left
    have hall : ∀ x, x ∉ R := fun x => by simp [hRe]
    have hconn : ∀ g : G, Γ.Reachable ((1 : G) : G ⧸ D) g := by
      intro g
      refine H.flag_ind (fun g => Γ.Reachable ((1 : G) : G ⧸ D) g) ?_ ?_ ?_
        (SimpleGraph.Reachable.refl _) g
      · intro g hg; exact hg.trans (hΓ g (hall _) (hall _)).reachable
      · intro g hg; rwa [H.pb]
      · intro g hg; rwa [H.pr]
    refine (finrank_le_of_separating E {((1 : G) : G ⧸ D), ((1 * a : G) : G ⧸ D)} ?_).trans
      Finset.card_le_two
    intro g hg h0
    obtain ⟨lam, mu, hlm⟩ := hslope g hg _ (hall ((1 : G) : G ⧸ D))
    have h1 := h0 _ (Finset.mem_insert_self _ _)
    have h2 := h0 ((1 * a : G) : G ⧸ D) (by simp)
    obtain ⟨e1, e2⟩ := hlm _ (SimpleGraph.Reachable.refl _) 1 rfl
    rw [h1] at e1
    rw [h2] at e2
    have hlam : lam = 0 := by
      have := hfree 1 (hall _)
      exact (mul_eq_zero.1 (by linear_combination e1 - e2 :
        lam * (f₀ (1 * a : G) - f₀ ((1 : G) : G ⧸ D)) = 0)).resolve_right this
    have hmu : mu = 0 := by rw [hlam] at e1; linarith
    funext x
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
    rw [(hlm _ (hconn k) k rfl).1, hlam, hmu]; simp
  right
  -- classes: points that no member of `E` separates
  let S : Setoid (G ⧸ D) :=
    { r := fun x y => ∀ g ∈ E, g x = g y
      iseqv := ⟨fun _ _ _ => rfl, fun h g hg => (h g hg).symm,
        fun h h' g hg => (h g hg).trans (h' g hg)⟩ }
  let rep : G ⧸ D → G ⧸ D := fun x => (Quotient.mk S x).out
  have hrep : ∀ x, ∀ g ∈ E, g (rep x) = g x := fun x => Quotient.exact (Quotient.out_eq (Quotient.mk S x))
  have hrep_eq : ∀ x y, (∀ g ∈ E, g x = g y) → rep x = rep y := fun x y h => by
    simp only [rep]; rw [Quotient.sound (s := S) h]
  -- components of free points, as finsets
  let comp : G ⧸ D → Finset (G ⧸ D) := fun x => Finset.univ.filter fun y => Γ.Reachable x y
  have hcomp : ∀ x y, y ∈ comp x ↔ Γ.Reachable x y := fun x y => by simp [comp]
  have hcomp_eq : ∀ x y, Γ.Reachable x y → comp x = comp y := fun x y h => by
    ext z; rw [hcomp, hcomp]; exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  -- every component has a neighbour in `R`
  have hnb : ∀ x, x ∉ R → ∃ h : G, Γ.Reachable x (h : G ⧸ D) ∧ ((h * a : G) : G ⧸ D) ∈ R := by
    intro x hx
    by_contra hcon
    push Not at hcon
    apply hRe
    rw [Finset.eq_empty_iff_forall_notMem]
    obtain ⟨h₀, rfl⟩ := QuotientGroup.mk_surjective x
    intro y
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective y
    apply hΓR (h₀ : G ⧸ D) _ ?_ hx
    refine H.flag_ind (fun g => Γ.Reachable (h₀ : G ⧸ D) (g : G ⧸ D)) ?_ ?_ ?_
      (SimpleGraph.Reachable.refl _) k
    · intro g hg; exact hg.trans (hΓ g (hΓR _ _ hg hx) (hcon g hg)).reachable
    · intro g hg; rwa [H.pb]
    · intro g hg; rwa [H.pr]
  -- the components whose neighbours in `R` all have one `f₀`-value
  let good : G ⧸ D → Prop := fun x => ∀ h h' : G, Γ.Reachable x (h : G ⧸ D) →
    Γ.Reachable x (h' : G ⧸ D) → ((h * a : G) : G ⧸ D) ∈ R → ((h' * a : G) : G ⧸ D) ∈ R →
    f₀ (h * a : G) = f₀ (h' * a : G)
  -- a chosen free point next to `R`, and its neighbour
  have hch : ∀ C : Finset (G ⧸ D), ∃ h : G, ∀ x, x ∉ R → C = comp x →
      Γ.Reachable x (h : G ⧸ D) ∧ ((h * a : G) : G ⧸ D) ∈ R := by
    intro C
    by_cases hC : ∃ x, x ∉ R ∧ C = comp x
    · obtain ⟨x, hx, rfl⟩ := hC
      obtain ⟨h, h1, h2⟩ := hnb x hx
      refine ⟨h, fun y hy hxy => ⟨?_, h2⟩⟩
      rw [← hcomp, ← hxy, hcomp]; exact h1
    · exact ⟨1, fun x hx hxC => absurd ⟨x, hx, hxC⟩ hC⟩
  choose ch hch using hch
  let 𝒞 : Finset (Finset (G ⧸ D)) :=
    (Finset.univ.filter fun x => x ∉ R ∧ good x).image comp
  have h𝒞 : ∀ C, C ∈ 𝒞 ↔ ∃ x, x ∉ R ∧ good x ∧ comp x = C := fun C => by
    simp [𝒞, and_assoc]
  let 𝒦 : Finset (G ⧸ D) := R.image rep
  -- `T` separates `E`
  have hdim : finrank ℚ E ≤ 𝒦.card + 𝒞.card := by
    refine (finrank_le_of_separating E (𝒦 ∪ 𝒞.image fun C => ((ch C : G) : G ⧸ D)) ?_).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
    intro g hg h0
    have hgR : ∀ x ∈ R, g x = 0 := fun x hx => by
      rw [← hrep x g hg]
      exact h0 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
    funext x
    by_cases hx : x ∈ R
    · exact hgR x hx
    obtain ⟨lam, mu, hlm⟩ := hslope g hg x hx
    have hz : lam = 0 ∧ mu = 0 := by
      by_cases hgood : good x
      · obtain ⟨h1, h2⟩ := hch (comp x) x hx rfl
        obtain ⟨e1, e2⟩ := hlm _ h1 _ rfl
        rw [hgR _ h2] at e2
        rw [h0 _ (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨comp x, (h𝒞 _).2 ⟨x, hx, hgood, rfl⟩, rfl⟩))] at e1
        have hlam : lam = 0 := (mul_eq_zero.1 (by linear_combination e1 - e2 :
          lam * (f₀ (ch (comp x) * a : G) - f₀ (ch (comp x) : G)) = 0)).resolve_right
            (hfree _ (hΓR _ _ h1 hx))
        exact ⟨hlam, by rw [hlam] at e1; linarith⟩
      · simp only [good] at hgood
        push Not at hgood
        obtain ⟨h, h', h1, h1', h2, h2', hne⟩ := hgood
        have e2 := (hlm _ h1 _ rfl).2
        have e2' := (hlm _ h1' _ rfl).2
        rw [hgR _ h2] at e2
        rw [hgR _ h2'] at e2'
        have hlam : lam = 0 := (mul_eq_zero.1 (by linear_combination e2' - e2 :
          lam * (f₀ (h * a : G) - f₀ (h' * a : G)) = 0)).resolve_right (sub_ne_zero.2 hne)
        exact ⟨hlam, by rw [hlam] at e2; linarith⟩
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
    rw [(hlm _ (SimpleGraph.Reachable.refl _) k rfl).1, hz.1, hz.2]; simp
  -- the class next to a component
  let K : G ⧸ D → Finset (G ⧸ D) := fun k => R.filter fun x => rep x = k
  have hK : ∀ k x, x ∈ K k ↔ x ∈ R ∧ rep x = k := fun k x => by simp [K]
  let cl : Finset (G ⧸ D) → G ⧸ D := fun C => rep ((ch C * a : G) : G ⧸ D)
  let 𝒞K : G ⧸ D → Finset (Finset (G ⧸ D)) := fun k => 𝒞.filter fun C => cl C = k
  have h𝒞K : ∀ k C, C ∈ 𝒞K k ↔ C ∈ 𝒞 ∧ cl C = k := fun k C => by simp [𝒞K]
  have hclosed : ∀ C ∈ 𝒞, ∀ h : G, (h : G ⧸ D) ∈ C →
      ((h * a : G) : G ⧸ D) ∈ C ∨ ((h * a : G) : G ⧸ D) ∈ K (cl C) := by
    intro C hC h hh
    obtain ⟨x, hx, hgood, rfl⟩ := (h𝒞 C).1 hC
    rw [hcomp] at hh
    by_cases h2 : ((h * a : G) : G ⧸ D) ∈ R
    · right
      rw [hK]
      refine ⟨h2, hrep_eq _ _ fun g hg => ?_⟩
      obtain ⟨h1, h3⟩ := hch (comp x) x hx rfl
      obtain ⟨lam, mu, hlm⟩ := hslope g hg x hx
      rw [(hlm _ hh _ rfl).2, (hlm _ h1 _ rfl).2, hgood _ _ hh h1 h2 h3]
    · left
      rw [hcomp]
      exact hh.trans (hΓ h (hΓR _ _ hh hx) h2).reachable
  have hCR : ∀ C ∈ 𝒞, ∀ x ∈ C, x ∉ R := by
    intro C hC x hx
    obtain ⟨y, hy, -, rfl⟩ := (h𝒞 C).1 hC
    exact hΓR _ _ ((hcomp _ _).1 hx) hy
  have hCdisj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, ∀ x, x ∈ C → x ∈ C' → C = C' := by
    intro C hC C' hC' x hx hx'
    obtain ⟨y, -, -, rfl⟩ := (h𝒞 C).1 hC
    obtain ⟨y', -, -, rfl⟩ := (h𝒞 C').1 hC'
    rw [hcomp_eq _ _ ((hcomp _ _).1 hx), hcomp_eq _ _ ((hcomp _ _).1 hx')]
  have hCadj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, ∀ h : G, (h : G ⧸ D) ∈ C → ((h * a : G) : G ⧸ D) ∈ C' →
      C = C' := by
    intro C hC C' hC' h hh hh'
    rcases hclosed C hC h hh with h1 | h1
    · exact hCdisj C hC C' hC' _ h1 hh'
    · exact absurd ((hK _ _).1 h1).1 (hCR C' hC' _ hh')
  -- a class with two points for every value taken on `R`
  have hpair : ∀ x ∈ R, ∃ h : G, f₀ (h : G) = f₀ x ∧ (h : G ⧸ D) ∈ R ∧ ((h * a : G) : G ⧸ D) ∈ R ∧
      rep ((h * a : G) : G ⧸ D) = rep (h : G ⧸ D) := by
    intro x hx
    obtain ⟨h₀, rfl, hh₀⟩ := (hR x).1 hx
    have : ∃ h : G, f₀ (h : G) = f₀ (h₀ : G) ∧ f₀ (h * a : G) = f₀ (h₀ : G) ∧
        f₀ (h * b * a : G) ≠ f₀ (h₀ : G) := by
      by_contra hcon
      push Not at hcon
      apply hnc
      have hall : ∀ g : G, f₀ (g : G) = f₀ (h₀ : G) ∧ f₀ (g * a : G) = f₀ (h₀ : G) := by
        intro g
        refine H.flag_ind (fun g => f₀ (g : G) = f₀ (h₀ : G) ∧ f₀ (g * a : G) = f₀ (h₀ : G))
          ?_ ?_ ?_ (g₀ := h₀) ⟨rfl, hh₀⟩ g
        · intro g hg; rw [H.aa]; exact hg.symm
        · intro g hg; rw [H.pb]; exact ⟨hg.1, hcon g hg.1 hg.2⟩
        · intro g hg; rw [H.pr, H.pra]; exact hg
      intro x y
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨k', rfl⟩ := QuotientGroup.mk_surjective y
      rw [(hall k).1, (hall k').1]
    obtain ⟨h, h1, h2, h3⟩ := this
    refine ⟨h, h1, (hR _).2 ⟨h, rfl, h2.trans h1.symm⟩,
      (hR _).2 ⟨h * a, rfl, by rw [H.aa]; exact h1.trans h2.symm⟩, hrep_eq _ _ fun g hg => ?_⟩
    have := hE g hg h
    rw [h1, h2, sub_self, zero_mul] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (sub_ne_zero.2 h3))
  have hR2 : 2 ≤ R.card := by
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hRe
    obtain ⟨h, -, h1, h2, -⟩ := hpair x hx
    rw [← Finset.card_pair (H.ne1 h)]
    apply Finset.card_le_card
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  -- counting flags in `K k` together with its components
  let U : G ⧸ D → Finset (G ⧸ D) := fun k => K k ∪ (𝒞K k).biUnion id
  let touch : Finset (G ⧸ D) → Finset G := fun C => (inner a b D Cᶜ)ᶜ
  have htouch : ∀ C g, g ∈ touch C ↔ (g : G ⧸ D) ∈ C ∨ ((g * a : G) : G ⧸ D) ∈ C ∨
      ((g * b * a : G) : G ⧸ D) ∈ C := fun C g => by
    simp only [touch, Finset.mem_compl, mem_inner]; tauto
  have htouchcard : ∀ C ∈ 𝒞, n * C.card + 2 * n ≤ (touch C).card := by
    intro C hC
    obtain ⟨x, hx, -, hxC⟩ := (h𝒞 C).1 hC
    have hxC' : x ∈ C := by rw [← hxC, hcomp]
    have hRC : R ⊆ Cᶜ := fun y hy => Finset.mem_compl.2 fun h => hCR C hC y h hy
    have h1 := H.inner_bound Cᶜ (hR2.trans (Finset.card_le_card hRC)) (fun h => by
      have := Finset.mem_univ x
      rw [← h, Finset.mem_compl] at this
      exact this hxC')
    have h2 := Finset.card_compl_add_card (inner a b D Cᶜ)
    have h3 := card_fiber (D := D) (Finset.univ : Finset (G ⧸ D))
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at h3
    have h4 := Finset.card_compl_add_card C
    rw [h3, ← h4, mul_add] at h2
    simp only [← hn] at h1 h2
    simp only [touch]
    omega
  have hcount : ∀ k, 2 * n * (𝒞K k).card + (inner a b D (K k)).card + n * (U k).card
      ≤ n * (K k).card + (inner a b D (U k)).card := by
    intro k
    have hUc : (U k).card = (K k).card + ∑ C ∈ 𝒞K k, C.card := by
      simp only [U]
      rw [Finset.card_union_of_disjoint, Finset.card_biUnion]
      · rfl
      · intro C hC C' hC' hne
        rw [Function.onFun, Finset.disjoint_left]
        exact fun x h1 h2 => hne (hCdisj C ((h𝒞K _ _).1 hC).1 C' ((h𝒞K _ _).1 hC').1 x h1 h2)
      · rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.1 hx'
        exact hCR C ((h𝒞K _ _).1 hC).1 x hxC ((hK _ _).1 hx).1
    have hsub : inner a b D (K k) ∪ (𝒞K k).biUnion touch ⊆ inner a b D (U k) := by
      intro g hg
      rw [Finset.mem_union] at hg
      rcases hg with hg | hg
      · rw [mem_inner] at hg ⊢
        exact ⟨Finset.mem_union_left _ hg.1, Finset.mem_union_left _ hg.2.1,
          Finset.mem_union_left _ hg.2.2⟩
      · obtain ⟨C, hC, hg⟩ := Finset.mem_biUnion.1 hg
        obtain ⟨hC1, hC2⟩ := (h𝒞K _ _).1 hC
        have hstep : ∀ h : G, (h : G ⧸ D) ∈ C → ((h * a : G) : G ⧸ D) ∈ U k := by
          intro h hh
          rcases hclosed C hC1 h hh with h1 | h1
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨C, hC, h1⟩)
          · rw [hC2] at h1; exact Finset.mem_union_left _ h1
        have hself : ∀ x ∈ C, x ∈ U k := fun x hx =>
          Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨C, hC, hx⟩)
        rw [htouch] at hg
        rw [mem_inner]
        rcases hg with hg | hg | hg
        · exact ⟨hself _ hg, hstep _ hg, hstep (g * b) (by rwa [H.pb])⟩
        · have h1 := hstep _ hg
          rw [H.aa] at h1
          have h2 := hstep (g * a * b) (by rwa [H.pb])
          rw [H.paba] at h2
          exact ⟨h1, hself _ hg, h2⟩
        · have h1 := hstep _ hg
          rw [H.aa, H.pb] at h1
          have h2 := hstep (g * b * a * b) (by rwa [H.pb])
          rw [H.paba, H.bb] at h2
          exact ⟨h1, h2, hself _ hg⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint, Finset.card_biUnion] at h1
    · have h2 : ∑ C ∈ 𝒞K k, (n * C.card + 2 * n) ≤ ∑ C ∈ 𝒞K k, (touch C).card :=
        Finset.sum_le_sum fun C hC => htouchcard C ((h𝒞K _ _).1 hC).1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h2
      rw [hUc, mul_add]
      nlinarith
    · intro C hC C' hC' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro g hg hg'
      apply hne
      have hC1 := ((h𝒞K _ _).1 hC).1
      have hC1' := ((h𝒞K _ _).1 hC').1
      rw [htouch] at hg hg'
      -- two corners of one triple
      have c12 : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, (g : G ⧸ D) ∈ C → ((g * a : G) : G ⧸ D) ∈ C' → C = C' :=
        fun C hC C' hC' => hCadj C hC C' hC' g
      have c13 : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, (g : G ⧸ D) ∈ C → ((g * b * a : G) : G ⧸ D) ∈ C' → C = C' :=
        fun C hC C' hC' h => hCadj C hC C' hC' (g * b) (by rwa [H.pb])
      have c23 : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, ((g * a : G) : G ⧸ D) ∈ C →
          ((g * b * a : G) : G ⧸ D) ∈ C' → C = C' := fun C hC C' hC' h h' =>
        hCadj C hC C' hC' (g * a * b) (by rwa [H.pb]) (by rwa [H.paba])
      rcases hg with hg | hg | hg <;> rcases hg' with hg' | hg' | hg'
      · exact hCdisj C hC1 C' hC1' _ hg hg'
      · exact c12 C hC1 C' hC1' hg hg'
      · exact c13 C hC1 C' hC1' hg hg'
      · exact (c12 C' hC1' C hC1 hg' hg).symm
      · exact hCdisj C hC1 C' hC1' _ hg hg'
      · exact c23 C hC1 C' hC1' hg hg'
      · exact (c13 C' hC1' C hC1 hg' hg).symm
      · exact (c23 C' hC1' C hC1 hg' hg).symm
      · exact hCdisj C hC1 C' hC1' _ hg hg'
    · rw [Finset.disjoint_left]
      intro g hg hg'
      obtain ⟨C, hC, hg'⟩ := Finset.mem_biUnion.1 hg'
      have hC1 := ((h𝒞K _ _).1 hC).1
      rw [mem_inner] at hg
      rw [htouch] at hg'
      rcases hg' with h | h | h
      · exact hCR C hC1 _ h ((hK _ _).1 hg.1).1
      · exact hCR C hC1 _ h ((hK _ _).1 hg.2.1).1
      · exact hCR C hC1 _ h ((hK _ _).1 hg.2.2).1
  have hinner_le : ∀ S : Finset (G ⧸ D), (inner a b D S).card ≤ n * S.card := fun S => by
    rw [← card_fiber S]
    apply Finset.card_le_card
    intro g hg
    simpa using (mem_inner.1 hg).1
  -- consequences for the number of components at a class
  have hc1 : ∀ k, 2 * n * (𝒞K k).card + (inner a b D (K k)).card ≤ n * (K k).card := fun k => by
    have := hcount k; have := hinner_le (U k); omega
  have hKU : ∀ k, (K k).card ≤ (U k).card := fun k =>
    Finset.card_le_card Finset.subset_union_left
  have hc2 : ∀ k, 2 ≤ (K k).card → U k ≠ Finset.univ →
      2 * n * (𝒞K k).card + (inner a b D (K k)).card + 2 * n ≤ n * (K k).card := fun k h2 hU => by
    have h3 := hcount k
    have h4 := H.inner_bound (U k) (h2.trans (hKU k)) hU
    simp only [← hn] at h4
    omega
  have hd1 : ∀ k, 2 * (𝒞K k).card ≤ (K k).card := fun k => by
    have h := hc1 k
    exact Nat.le_of_mul_le_mul_left (by nlinarith : n * (2 * (𝒞K k).card) ≤ n * (K k).card) hnpos
  have hd2 : ∀ k, 2 ≤ (K k).card → U k ≠ Finset.univ → 2 * (𝒞K k).card + 2 ≤ (K k).card :=
    fun k h2 hU => by
      have h := hc2 k h2 hU
      exact Nat.le_of_mul_le_mul_left
        (by nlinarith : n * (2 * (𝒞K k).card + 2) ≤ n * (K k).card) hnpos
  have hd3 : ∀ k, (inner a b D (K k)).Nonempty → 2 * (𝒞K k).card < (K k).card := fun k hne => by
    have h := hc1 k
    have := Finset.card_pos.2 hne
    exact Nat.lt_of_mul_lt_mul_left (a := n) (by nlinarith)
  -- sums over classes
  have hsumR : R.card = ∑ k ∈ 𝒦, (K k).card :=
    Finset.card_eq_sum_card_fiberwise fun x hx => Finset.mem_image_of_mem _ hx
  have hsumC : 𝒞.card = ∑ k ∈ 𝒦, (𝒞K k).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro C hC
    obtain ⟨x, hx, -, hxC⟩ := (h𝒞 C).1 hC
    exact Finset.mem_image_of_mem _ (hch C x hx hxC.symm).2
  have hrange : (Finset.univ.image f₀).card ≤ (R.image f₀).card + Rᶜ.card := by
    have : Finset.univ.image f₀ = R.image f₀ ∪ Rᶜ.image f₀ := by
      rw [← Finset.image_union, Finset.union_compl]
    rw [this]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hRc := Finset.card_compl_add_card R
  have hvals : (R.image f₀).card ≤ (𝒦.filter fun k => 2 ≤ (K k).card).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := f₀))
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨h, h1, h2, h3, h4⟩ := hpair x hx
    refine Finset.mem_image.2 ⟨rep (h : G ⧸ D), Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem _ h2, ?_⟩, by rw [hrep _ f₀ hf₀, h1]⟩
    rw [← Finset.card_pair (H.ne1 h)]
    apply Finset.card_le_card
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact (hK _ _).2 ⟨h2, rfl⟩
    · exact (hK _ _).2 ⟨h3, h4⟩
  -- where `Z` sits when it has more than one point
  have hZK : Tight a b D Z → ∃ k ∈ 𝒦, 2 ≤ (K k).card ∧ (𝒞K k).card + Z.card ≤ (K k).card + 1 := by
    intro hT
    obtain ⟨z, hz⟩ := hT.ne
    have hZR : ∀ x ∈ Z, x ∈ K (rep z) := fun x hx => by
      obtain ⟨h, rfl, hh⟩ := hT.nb x hx
      exact (hK _ _).2 ⟨(hR _).2 ⟨h, rfl, hZE f₀ hf₀ _ hh _ hx⟩,
        hrep_eq _ _ fun g' hg' => hZE g' hg' _ hx _ hz⟩
    refine ⟨rep z, Finset.mem_image_of_mem _ ((hK _ _).1 (hZR _ hz)).1, ?_, ?_⟩
    · obtain ⟨h, rfl, hh⟩ := hT.nb z hz
      rw [← Finset.card_pair (H.ne1 h)]
      apply Finset.card_le_card
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      exacts [hZR _ hz, hZR _ hh]
    · refine hT.gap (K (rep z)) (𝒞K (rep z)) hZR ?_ ?_ ?_ ?_ (hc1 _)
      · intro C hC
        obtain ⟨x, -, -, hxC⟩ := (h𝒞 C).1 ((h𝒞K _ _).1 hC).1
        exact ⟨x, by rw [← hxC, hcomp]⟩
      · exact fun C hC x hx hxK => hCR C ((h𝒞K _ _).1 hC).1 x hx ((hK _ _).1 hxK).1
      · exact fun C hC C' hC' => hCdisj C ((h𝒞K _ _).1 hC).1 C' ((h𝒞K _ _).1 hC').1
      · intro C hC h hh
        have := hclosed C ((h𝒞K _ _).1 hC).1 h hh
        rwa [((h𝒞K _ _).1 hC).2] at this
  by_cases hU : ∃ k ∈ 𝒦, 2 ≤ (K k).card ∧ U k = Finset.univ
  · -- one class only
    obtain ⟨k, hk, hk2, hUk⟩ := hU
    have hRK : ∀ x ∈ R, rep x = k := by
      intro x hx
      have : x ∈ U k := hUk ▸ Finset.mem_univ x
      rcases Finset.mem_union.1 this with h | h
      · exact ((hK _ _).1 h).2
      · obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.1 h
        exact absurd hx (hCR C ((h𝒞K _ _).1 hC).1 x hxC)
    have h𝒦 : 𝒦 = {k} := by
      ext x
      rw [Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact hRK y hy
      · rintro rfl; exact hk
    have h1 : (R.image f₀).card ≤ 1 := by
      refine hvals.trans ((Finset.card_filter_le _ _).trans ?_)
      simp [h𝒦]
    rw [h𝒦] at hsumR hsumC hdim
    rw [Finset.sum_singleton] at hsumR hsumC
    rw [Finset.card_singleton] at hdim
    have h3 := hd1 k
    rcases hZ with hz | hz
    · omega
    · obtain ⟨k', hk', h4, h5⟩ := hZK hz
      rw [h𝒦, Finset.mem_singleton] at hk'
      subst hk'
      omega
  · push Not at hU
    have hterm : ∀ k ∈ 𝒦, 1 + (𝒞K k).card + (if 2 ≤ (K k).card then 1 else 0) ≤ (K k).card := by
      intro k hk
      by_cases h2 : 2 ≤ (K k).card
      · have := hd2 k h2 (hU k hk h2)
        rw [ite_eq_left h2]; omega
      · have := hd1 k
        obtain ⟨x, hx, hxk⟩ := Finset.mem_image.1 hk
        have : 0 < (K k).card := Finset.card_pos.2 ⟨x, (hK _ _).2 ⟨hx, hxk⟩⟩
        rw [ite_eq_right h2]; omega
    have hsplit : ∑ k ∈ 𝒦, (1 + (𝒞K k).card + (if 2 ≤ (K k).card then 1 else 0))
        = 𝒦.card + 𝒞.card + (𝒦.filter fun k => 2 ≤ (K k).card).card := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hsumC, Finset.card_filter]
      simp
    rcases hZ with hz | hz
    · have := Finset.sum_le_sum hterm
      rw [hsplit, ← hsumR] at this
      omega
    · obtain ⟨k, hk, h4, h5⟩ := hZK hz
      have h6 := Finset.sum_le_sum fun k' (hk' : k' ∈ 𝒦.erase k) => hterm k' (Finset.mem_of_mem_erase hk')
      rw [← Finset.add_sum_erase _ _ hk, ite_eq_left h4] at hsplit
      rw [← Finset.add_sum_erase _ _ hk] at hsumR
      omega

open Classical in
/-- Four points with a triple among them. -/
lemma Tight.of_four {Z : Finset (G ⧸ D)} (h4 : Z.card = 4) (hin : (inner a b D Z).Nonempty)
    (hn : ∀ x ∈ Z, ∃ h : G, (h : G ⧸ D) = x ∧ ((h * a : G) : G ⧸ D) ∈ Z) : Tight a b D Z := by
  obtain ⟨g, hg⟩ := hin
  refine ⟨Finset.card_pos.1 (by omega), hn, fun K P hK _ _ _ _ hc => ?_⟩
  have h1 : 0 < (inner a b D K).card := Finset.card_pos.2 ⟨g, by
    rw [mem_inner] at hg ⊢; exact ⟨hK hg.1, hK hg.2.1, hK hg.2.2⟩⟩
  have h2 := Finset.card_le_card hK
  have h3 : 2 * P.card < K.card := Nat.lt_of_mul_lt_mul_left (a := Nat.card D) (by nlinarith)
  omega

open Classical in
/-- The case of one point, or four points with a triple among them. -/
theorem Setting.rank_bound (H : Setting a b r D) (f₀ : G ⧸ D → ℚ) (E : Submodule ℚ (G ⧸ D → ℚ))
    (hE : ∀ g ∈ E, ∀ h : G,
      (f₀ (h * a : G) - f₀ (h : G)) * (g (h * b * a : G) - g (h : G))
        = (f₀ (h * b * a : G) - f₀ (h : G)) * (g (h * a : G) - g (h : G)))
    (Z : Finset (G ⧸ D)) (hZE : ∀ g ∈ E, ∀ x ∈ Z, ∀ y ∈ Z, g x = g y) (hf₀ : f₀ ∈ E)
    (hZ : Z.card = 1 ∨ Z.card = 4 ∧ (inner a b D Z).Nonempty ∧
      ∀ x ∈ Z, ∃ h : G, (h : G ⧸ D) = x ∧ ((h * a : G) : G ⧸ D) ∈ Z)
    (hnc : ¬ ∀ x y, f₀ x = f₀ y) :
    finrank ℚ E ≤ 2 ∨
      finrank ℚ E + (Finset.univ.image f₀).card + Z.card ≤ Fintype.card (G ⧸ D) + 3 := by
  exact H.rank_bound_gen f₀ E hE Z hZE hf₀ (hZ.imp id fun h => Tight.of_four h.1 h.2.1 h.2.2) hnc

end TheoremD
