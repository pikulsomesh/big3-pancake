import Order3.PureB
import Mathlib.Algebra.BigOperators.Fin

/-! The pure case, part 3: `D` has index 4 and `r^6 = 1`. The first fact comes from a transfer
homomorphism: `r` is a product of two elements of order 3, so the cube of its transfer is 1. -/

namespace Order3

variable {G : Type*} [Group G]

/-- The transfer, for any list `s` of representatives of the cosets that are met. -/
lemma exists_transfer {ι : Type*} [Fintype ι] [DecidableEq ι] (K R : Subgroup G) {M : Type*}
    [CommGroup M] (φ : R →* M) (s : ι → G) (hs : ∀ g ∈ K, ∀ i, ∃ j, s i * g * (s j)⁻¹ ∈ R)
    (hu : ∀ i j, s i * (s j)⁻¹ ∈ R → i = j) :
    ∃ V : K →* M, ∀ (g : K) (f : ι → ι) (hf : ∀ i, s i * g * (s (f i))⁻¹ ∈ R),
      V g = ∏ i, φ ⟨_, hf i⟩ := by
  choose F hF using fun (g : K) i => hs g g.2 i
  have huniq : ∀ (g : K) (f : ι → ι), (∀ i, s i * g * (s (f i))⁻¹ ∈ R) → f = F g := by
    intro g f hf
    funext i
    refine hu _ _ ?_
    have := R.mul_mem (R.inv_mem (hf i)) (hF g i)
    simpa [mul_assoc] using this
  have hinj : ∀ g, Function.Injective (F g) := by
    intro g i j hij
    refine hu _ _ ?_
    have h1 := hF g i
    rw [hij] at h1
    have := R.mul_mem h1 (R.inv_mem (hF g j))
    simpa [mul_assoc] using this
  have hval : ∀ (g : K) (f : ι → ι) (hf : ∀ i, s i * g * (s (f i))⁻¹ ∈ R),
      ∏ i, φ ⟨_, hF g i⟩ = ∏ i, φ ⟨_, hf i⟩ := by
    intro g f hf
    obtain rfl := huniq g f hf
    rfl
  refine ⟨MonoidHom.mk' (fun g => ∏ i, φ ⟨_, hF g i⟩) fun g h => ?_, fun g f hf => hval g f hf⟩
  have hm : ∀ i, s i * (g * h : K) * (s (F h (F g i)))⁻¹ ∈ R := by
    intro i
    have := R.mul_mem (hF g i) (hF h (F g i))
    simpa [mul_assoc] using this
  change ∏ i, φ ⟨_, hF (g * h) i⟩ = (∏ i, φ ⟨_, hF g i⟩) * ∏ i, φ ⟨_, hF h i⟩
  rw [hval (g * h) _ hm, ← Equiv.prod_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hinj g)))
    (fun i => φ ⟨_, hF h i⟩), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← map_mul]
  congr 1
  ext
  simp [mul_assoc]

namespace Per
variable {p b c : G} {χ : G →* ℤˣ} {s m : ℕ} (P : Per p b c s m) (H : Tri p b c χ)
include P H

/-- `b` inverts `r^m`. -/
lemma b_tau : b * (p * c) ^ (m : ℤ) * b = (p * c) ^ (-(m : ℤ)) := by
  obtain ⟨e, he⟩ := H.even_D ((P.per m).2 dvd_rfl) (by
    simp only [map_mul, H.x_r, H.xb]; decide)
  have hme : (m : ℤ) ∣ e := by
    rw [← P.per, ← he]
    simp only [← mul_assoc]
    rw [H.b2, one_mul, H.bb]; exact r_mem _
  obtain ⟨i, rfl⟩ := hme
  have hb : ∀ k : ℤ, b * (p * c) ^ ((m : ℤ) * k) * b = (p * c) ^ ((m : ℤ) * (i * k)) := by
    intro k
    have := conj_zpow (i := k) (a := b) (b := (p * c) ^ (m : ℤ))
    rw [H.bi, he, ← zpow_mul, ← zpow_mul] at this
    rw [← this, mul_assoc]
  have hp : ∀ k : ℤ, p * (p * c) ^ ((m : ℤ) * k) * p = (p * c) ^ ((m : ℤ) * (-k)) := by
    intro k; rw [H.p_r, H.pp]; congr 1; ring
  have h1 : (p * c) ^ ((m : ℤ) * (i * 1)) = (p * c) ^ ((m : ℤ) * (i * -(i * 1))) := by
    have e1 : (p * c) ^ ((m : ℤ) * (i * 1)) = p * (b * (p * (p * c) ^ ((m : ℤ) * 1) * p) * b) * p := by
      rw [hp, hb, hp]; congr 1; ring
    calc (p * c) ^ ((m : ℤ) * (i * 1))
        = p * (b * (p * (p * c) ^ ((m : ℤ) * 1) * p) * b) * p := e1
      _ = (p * b * p) * (p * c) ^ ((m : ℤ) * 1) * (p * b * p) := by group
      _ = (b * p * b) * (p * c) ^ ((m : ℤ) * 1) * (b * p * b) := by rw [H.pbp]
      _ = b * (p * (b * (p * c) ^ ((m : ℤ) * 1) * b) * p) * b := by group
      _ = _ := by rw [hb, hp, hb]
  have h2 : (p * c) ^ ((m : ℤ) * (i * (i * 1))) = (p * c) ^ ((m : ℤ) * 1) := by
    rw [← hb, ← hb]; simp only [← mul_assoc]; rw [H.b2, one_mul, H.bb]
  rw [he]
  calc (p * c) ^ ((m : ℤ) * i) = (p * c) ^ ((m : ℤ) * (i * -(i * 1))) := by rw [← h1, mul_one]
    _ = ((p * c) ^ ((m : ℤ) * (i * (i * 1))))⁻¹ := by rw [← zpow_neg]; congr 1; ring
    _ = _ := by rw [h2, mul_one, zpow_neg]

/-- The index of `D` is 4. -/
lemma m3 : m = 3 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := P.m0; omega⟩
  let R := Subgroup.zpowers (p * c)
  let sec : Option (Fin (n + 1)) → G := fun o => o.elim 1 fun i => c * b * (p * c) ^ (i : ℤ)
  have hRD : ∀ x ∈ R, x ∈ Dh p c := by
    rintro x ⟨i, rfl⟩; exact r_mem i
  have hDR : ∀ x ∈ Dh p c, χ x = 1 → x ∈ R := fun x hx h => by
    obtain ⟨i, rfl⟩ := H.even_D hx h; exact ⟨i, rfl⟩
  have xs : ∀ i, χ (sec i) = 1 := by
    rintro (_ | i)
    · simp [sec]
    · simp only [sec, Option.elim, map_mul, H.x_r, H.xb, H.xc]; decide
  have hinv : ∀ i : ℤ, (c * b * (p * c) ^ i)⁻¹ = (b * (p * c) ^ i)⁻¹ * c := by
    intro i; rw [mul_assoc, mul_inv_rev, H.ci]
  let _ : CommGroup R := { (inferInstance : Group R) with
    mul_comm := by
      rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      ext; exact zpow_mul_comm _ i j }
  obtain ⟨V, hV⟩ := exists_transfer χ.ker R (MonoidHom.id R) (M := R) sec (by
    intro g hg i
    have hx : χ (sec i * g) = 1 := by rw [map_mul, xs, (MonoidHom.mem_ker).1 hg, mul_one]
    rcases P.cover H (sec i * g) with h | ⟨t, h⟩
    · exact ⟨none, hDR _ (by simpa [sec] using h) (by simp [sec, map_mul] at hx ⊢; exact hx)⟩
    · have h1 := Int.emod_nonneg t (b := ((n + 1 : ℕ) : ℤ)) (by omega)
      have h2 := Int.emod_lt_of_pos t (b := ((n + 1 : ℕ) : ℤ)) (by omega)
      have h3 : Same p c (sec i * g) (b * (p * c) ^ (t % ((n + 1 : ℕ) : ℤ))) :=
        h.trans ((P.same_iff H _ _).2 (Int.dvd_self_sub_emod))
      refine ⟨some ⟨(t % ((n + 1 : ℕ) : ℤ)).toNat, by omega⟩, hDR _ ?_ ?_⟩
      · simp only [sec, Option.elim]
        rw [Int.toNat_of_nonneg h1, hinv, ← mul_assoc]
        exact Subgroup.mul_mem _ h3 c_mem
      · rw [map_mul, hx, map_inv, xs]; simp) (by
    rintro (_ | i) (_ | j) h
    · rfl
    · exfalso
      have := hRD _ h
      simp only [sec, Option.elim, one_mul] at this
      have := (Subgroup.inv_mem_iff _).1 this
      rw [mul_assoc] at this
      exact P.bD ((Subgroup.mul_mem_cancel_right _ (r_mem _)).1 ((Subgroup.mul_mem_cancel_left _ c_mem).1 this))
    · exfalso
      have := hRD _ h
      simp only [sec, Option.elim, inv_one, mul_one] at this
      rw [mul_assoc] at this
      exact P.bD ((Subgroup.mul_mem_cancel_right _ (r_mem _)).1 ((Subgroup.mul_mem_cancel_left _ c_mem).1 this))
    · have := hRD _ h
      simp only [sec, Option.elim] at this
      rw [hinv, ← mul_assoc, mul_assoc c b, mul_assoc c] at this
      have h' := (P.same_iff H _ _).1
        ((Subgroup.mul_mem_cancel_left _ c_mem).1 ((Subgroup.mul_mem_cancel_right _ c_mem).1 this))
      congr 1
      ext
      have := Int.eq_zero_of_abs_lt_dvd h' (by rw [abs_lt]; constructor <;> omega)
      omega)
  -- the transfer of `r`
  have hr : p * c ∈ χ.ker := by simp [MonoidHom.mem_ker, H.xp, H.xc]
  let f : Option (Fin (n + 1)) → Option (Fin (n + 1)) := fun o =>
    o.map (Fin.lastCases 0 fun i => i.succ)
  have hs0 : sec none * (p * c) * (sec (f none))⁻¹ = p * c := by simp [sec, f]
  have hs1 : ∀ i : Fin n, sec (some i.castSucc) * (p * c) * (sec (f (some i.castSucc)))⁻¹ = 1 := by
    intro i
    simp only [sec, f, Option.map_some, Option.elim, Fin.lastCases_castSucc, Fin.val_castSucc,
      Fin.val_succ]
    rw [mul_assoc (c * b), ← zpow_add_one]
    push_cast; exact mul_inv_cancel _
  have hs2 : sec (some (Fin.last n)) * (p * c) * (sec (f (some (Fin.last n))))⁻¹
      = (p * c) ^ ((n + 1 : ℕ) : ℤ) := by
    simp only [sec, f, Option.map_some, Option.elim, Fin.lastCases_last, Fin.val_last, Fin.val_zero]
    rw [mul_assoc (c * b), ← zpow_add_one, hinv]
    have h1 := P.b_tau H
    push_cast at h1 ⊢
    calc c * b * (p * c) ^ ((n : ℤ) + 1) * ((b * (p * c) ^ (0 : ℤ))⁻¹ * c)
        = c * (b * (p * c) ^ ((n : ℤ) + 1) * b) * c := by
          rw [zpow_zero, mul_one, H.bi]; simp only [mul_assoc]
      _ = _ := by rw [h1, H.c_r, neg_neg, H.cc]
  have hf : ∀ i, sec i * (⟨p * c, hr⟩ : χ.ker) * (sec (f i))⁻¹ ∈ R := by
    rintro (_ | i)
    · change sec none * (p * c) * _ ∈ R; rw [hs0]; exact Subgroup.mem_zpowers _
    · change sec (some i) * (p * c) * _ ∈ R
      induction i using Fin.lastCases with
      | last => rw [hs2]; exact ⟨_, rfl⟩
      | cast i => rw [hs1]; exact R.one_mem
  have hVr : ((V ⟨p * c, hr⟩ : R) : G) = (p * c) ^ ((n : ℤ) + 2) := by
    rw [hV _ f hf, Fintype.prod_option, Fin.prod_univ_castSucc, Finset.prod_eq_one (fun i _ => by
      rw [MonoidHom.id_apply]; exact Subtype.ext (hs1 i)), one_mul]
    simp only [MonoidHom.id_apply, Subgroup.coe_mul]
    rw [show sec none * (⟨p * c, hr⟩ : χ.ker) * (sec (f none))⁻¹ = p * c from hs0,
      show sec (some (Fin.last n)) * (⟨p * c, hr⟩ : χ.ker) * (sec (f (some (Fin.last n))))⁻¹ = _ from hs2,
      ← zpow_one_add]
    congr 1; push_cast; ring
  -- its cube is 1
  have h3 : (V ⟨p * c, hr⟩) ^ 3 = 1 := by
    have hpb : p * b ∈ χ.ker := by simp [MonoidHom.mem_ker, H.xp, H.xb]
    have hbc : b * c ∈ χ.ker := by simp [MonoidHom.mem_ker, H.xc, H.xb]
    have e : (⟨p * c, hr⟩ : χ.ker) = ⟨p * b, hpb⟩ * ⟨b * c, hbc⟩ := by
      ext; change p * c = p * b * (b * c); rw [← mul_assoc, H.bb]
    rw [e, map_mul, mul_pow, ← map_pow, ← map_pow]
    have e1 : (⟨p * b, hpb⟩ : χ.ker) ^ 3 = 1 := by
      ext; change (p * b) ^ 3 = 1
      calc (p * b) ^ 3 = (p * b * p) * (b * p * b) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = 1 := by rw [H.pbp]; simp only [← mul_assoc]; rw [H.bb, H.pp, H.b2]
    have e2 : (⟨b * c, hbc⟩ : χ.ker) ^ 3 = 1 := by
      ext; change (b * c) ^ 3 = 1
      calc (b * c) ^ 3 = (b * c * b) * (c * b * c) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = 1 := by rw [H.bcb]; simp only [← mul_assoc]; rw [H.cc, H.bb, H.c2]
    rw [e1, e2, map_one, one_mul]
  have h4 : (p * c) ^ (((n : ℤ) + 2) * 3) = 1 := by
    have := congrArg (Subtype.val) h3
    simp only [Subgroup.coe_pow, hVr, Subgroup.coe_one] at this
    rw [zpow_mul]; exact_mod_cast this
  have h5 : ((n + 1 : ℕ) : ℤ) ∣ ((n : ℤ) + 2) * 3 := by
    rw [← P.per, h4, mul_one, H.b2]; exact Subgroup.one_mem _
  have h6 : ((n + 1 : ℕ) : ℤ) ∣ 3 := by
    obtain ⟨x, hx⟩ := h5
    exact ⟨x - 3, by push_cast at hx ⊢; linear_combination hx⟩
  have h7 : (n + 1) ∣ 3 := by exact_mod_cast h6
  rcases (Nat.dvd_prime Nat.prime_three).1 h7 with h | h
  · exact absurd h (P.m1 H)
  · exact h

end Per

/-- The relations leave only two possible kernels. -/
lemma Tri.tau_sq {p b c : G} {χ : G →* ℤˣ} (H : Tri p b c χ) (hbt : b * (p * c) ^ (3 : ℤ) * b = (p * c) ^ (-3 : ℤ))
    (j : ℤ) (h1 : b * (p * c * p) * b = (p * c) ^ (3 * j) * (p * c * p)) : (p * c) ^ (6 : ℤ) = 1 := by
  have bz : ∀ k : ℤ, b * (p * c) ^ (3 * k) = (p * c) ^ (3 * -k) * b := by
    intro k
    have := conj_zpow (i := k) (a := b) (b := (p * c) ^ (3 : ℤ))
    rw [H.bi, hbt, ← zpow_mul, ← zpow_mul] at this
    rw [show (3 * -k : ℤ) = -3 * k by ring, this, H.bb]
  have pz : ∀ k : ℤ, p * (p * c) ^ (3 * k) = (p * c) ^ (3 * -k) * p := by
    intro k; rw [H.p_r]; congr 2; ring
  have cz : ∀ k : ℤ, c * (p * c) ^ (3 * k) = (p * c) ^ (3 * -k) * c := by
    intro k; rw [H.c_r]; congr 2; ring
  have zz : ∀ (k l : ℤ) (x : G), (p * c) ^ (3 * k) * ((p * c) ^ (3 * l) * x) = (p * c) ^ (3 * (k + l)) * x := by
    intro k l x; rw [← mul_assoc, ← zpow_add]; congr 2; ring
  have yz : ∀ k : ℤ, (p * c * p) * (p * c) ^ (3 * k) = (p * c) ^ (3 * -k) * (p * c * p) := by
    intro k
    rw [mul_assoc, pz, ← mul_assoc, mul_assoc p c, cz, ← mul_assoc p, pz, neg_neg]
    simp only [mul_assoc]
  -- `y b y`
  have h2 : (p * c * p) * b * (p * c * p) = (p * c) ^ (3 * -j) * b := by
    have e : b * (p * c * p) = (p * c) ^ (3 * j) * (p * c * p) * b := by rw [← h1, H.bb]
    rw [mul_assoc, e, ← mul_assoc, ← mul_assoc, yz]
    simp only [← mul_assoc]
    rw [H.pp, H.cc, H.pp]
  have h3 : c * p * c = (p * c) ^ (3 * (-1 : ℤ)) * (p * c * p) := by
    have : p * c * p = (p * c) ^ (1 : ℤ) * p := by rw [zpow_one]
    rw [this, ← mul_assoc, ← zpow_add, show (3 * (-1 : ℤ) + 1) = -1 - 1 by ring, ← H.r_c, zpow_neg_one, H.r_inv]
  have h4 : p * (c * b * c) * p = (p * c) ^ (3 * (2 + j)) * (c * b * c) := by
    have e : p * (c * b * c) * p = c * ((c * p * c) * b * (c * p * c)) * c := by
      simp only [← mul_assoc]; rw [H.c2, one_mul, H.cc]
    have e2 : (c * p * c) * b * (c * p * c) = (p * c) ^ (3 * (-2 - j)) * b := by
      rw [h3]
      calc (p * c) ^ (3 * (-1 : ℤ)) * (p * c * p) * b * ((p * c) ^ (3 * (-1 : ℤ)) * (p * c * p))
          = (p * c) ^ (3 * (-1 : ℤ)) * ((p * c * p) * (b * (p * c) ^ (3 * (-1 : ℤ)))) * (p * c * p) := by
            simp only [mul_assoc]
        _ = (p * c) ^ (3 * (-1 : ℤ)) * ((p * c * p) * (p * c) ^ (3 * -(-1 : ℤ))) * b * (p * c * p) := by
            rw [bz]; simp only [mul_assoc]
        _ = (p * c) ^ (3 * (-1 : ℤ)) * ((p * c) ^ (3 * -(-(-1 : ℤ))) * ((p * c * p) * b * (p * c * p))) := by
            rw [yz]; simp only [mul_assoc]
        _ = _ := by rw [h2, zz, zz]; congr 2
    rw [e, e2, ← mul_assoc, cz]; simp only [mul_assoc]; congr 2; ring
  have h5 : (p * b * p) * c * (p * b * p) = (p * c) ^ (3 * -j) * c := by
    calc (p * b * p) * c * (p * b * p) = p * (b * (p * c * p) * b) * p := by simp only [mul_assoc]
      _ = (p * (p * c) ^ (3 * j)) * (p * c * p) * p := by rw [h1]; simp only [mul_assoc]
      _ = _ := by rw [pz]; simp only [← mul_assoc]; rw [H.pp, H.pp]
  have h6 : p * b * (p * b * p) = b := by
    rw [H.pbp]; simp only [← mul_assoc]; rw [H.bb, H.p2, one_mul]
  have h6' : (p * b * p) * (b * p) = b := by
    rw [H.pbp]; simp only [← mul_assoc]; rw [H.bb, H.pp]
  have h7 : b * c * b = (p * c) ^ (3 * (2 : ℤ)) * (b * c * b) := by
    calc b * c * b = (p * b * (p * b * p)) * c * ((p * b * p) * (b * p)) := by rw [h6, h6']
      _ = p * b * ((p * b * p) * c * (p * b * p)) * (b * p) := by simp only [mul_assoc]
      _ = p * (b * (p * c) ^ (3 * -j)) * c * (b * p) := by rw [h5]; simp only [mul_assoc]
      _ = (p * (p * c) ^ (3 * - -j)) * (b * c * b) * p := by rw [bz]; simp only [mul_assoc]
      _ = (p * c) ^ (3 * - - -j) * (p * (c * b * c) * p) := by rw [pz, H.bcb]; simp only [mul_assoc]
      _ = _ := by rw [h4, zz, H.bcb]; congr 2; ring
  exact (mul_eq_right.1 h7.symm)

end Order3
