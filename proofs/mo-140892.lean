import OMAStatements.S_mo_140892

open OMA.S_mo_140892

namespace OMA.P_mo_140892

variable {K : Type*} [Field K] {σ : K ≃+* K}

private lemma iterate_map_mul (k : ℕ) (a b : K) :
    (σ^[k]) (a * b) = (σ^[k]) a * (σ^[k]) b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, map_mul]

private lemma iterate_map_zero (k : ℕ) : (σ^[k]) (0 : K) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, map_zero]

private lemma iterate_eq_of_fixed {a : K} (ha : σ a = a) (k : ℕ) :
    (σ^[k]) a = a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, ha]

private lemma iterate_mul_eq_self {m : ℕ} (hσm : ∀ a : K, (σ^[m]) a = a) (q : ℕ) (a : K) :
    (σ^[q * m]) a = a := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hσm, ih]

private lemma coeff_monomial_one_mul (i : ℕ) (f : SkewPoly K σ) (k : ℕ) :
    (SkewPoly.monomial (σ := σ) i (1 : K) * f).toPoly.coeff k =
      if i ≤ k then (σ^[i]) (f.toPoly.coeff (k - i)) else 0 := by
  change (∑ a ∈ (Polynomial.monomial i (1 : K)).support, ∑ b ∈ f.toPoly.support,
    Polynomial.monomial (a + b)
      ((Polynomial.monomial i (1 : K)).coeff a * (σ^[a]) (f.toPoly.coeff b))).coeff k = _
  rw [Polynomial.support_monomial i (one_ne_zero : (1 : K) ≠ 0), Finset.sum_singleton]
  simp only [Polynomial.coeff_monomial_same, one_mul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  by_cases hik : i ≤ k
  · rw [if_pos hik]
    by_cases hmem : k - i ∈ f.toPoly.support
    · rw [Finset.sum_eq_single (k - i)]
      · rw [if_pos (Nat.add_sub_of_le hik)]
      · intro b _ hne
        rw [if_neg]
        omega
      · intro hnot; exact absurd hmem hnot
    · rw [Polynomial.mem_support_iff, not_not] at hmem
      rw [hmem, iterate_map_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [if_neg]
      intro heq
      have : b = k - i := by omega
      subst this
      exact Polynomial.mem_support_iff.mp hb hmem
  · rw [if_neg hik]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    omega

private lemma coeff_coord (m : ℕ) (hm : 0 < m) (j : Fin m) (g : SkewPoly K σ) (q : ℕ) :
    (SkewPoly.coord m j g).coeff q = g.toPoly.coeff (q * m + j.1) := by
  unfold SkewPoly.coord
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hq : q < g.toPoly.natDegree + 1
  · rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hne
      rw [if_neg hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hq) hnot
  · have hdeg : g.toPoly.natDegree < q * m + j.1 := by
      have h1 : g.toPoly.natDegree + 1 ≤ q := Nat.le_of_not_lt hq
      have h2 : q ≤ q * m := Nat.le_mul_of_pos_right q hm
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [if_neg]
    have := Finset.mem_range.mp hb
    omega

private lemma coeff_rightMulMatrix (m : ℕ) (hm : 0 < m) (f : SkewPoly K σ) (j i : Fin m) (q : ℕ) :
    (SkewPoly.rightMulMatrix m f j i).coeff q =
      if i.1 ≤ q * m + j.1 then (σ^[i.1]) (f.toPoly.coeff (q * m + j.1 - i.1)) else 0 := by
  unfold SkewPoly.rightMulMatrix
  rw [coeff_coord m hm j _ q, coeff_monomial_one_mul]

/-- The cyclic shift permutation `i ↦ (i + 1) mod m` on `Fin m`. -/
private def cyclePerm (m : ℕ) (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun i := if h : i.1 + 1 < m then ⟨i.1 + 1, h⟩ else ⟨0, hm⟩
  invFun i := if h : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else ⟨m - 1, by omega⟩
  left_inv i := by
    by_cases h : i.1 + 1 < m
    · simp [h]
    · have hi : i.1 = m - 1 := by omega
      simp only [dif_neg h, Nat.lt_irrefl, ↓reduceDIte]
      exact Fin.ext hi.symm
  right_inv i := by
    by_cases h : 0 < i.1
    · have hlt : i.1 - 1 + 1 < m := by omega
      simp only [dif_pos h, dif_pos hlt]
      apply Fin.ext
      dsimp only
      omega
    · have hi : i.1 = 0 := by omega
      have hnot : ¬ (m - 1 + 1 < m) := by omega
      simp only [dif_neg h, dif_neg hnot]
      exact Fin.ext hi.symm

/-- The shift matrix `P` representing left multiplication by `x` on the `K[x^m]`-basis
`1, x, ..., x^(m-1)`. -/
private noncomputable def shiftMatrix (K : Type*) [Field K] (m : ℕ) :
    Matrix (Fin m) (Fin m) (Polynomial K) :=
  fun k j =>
    if k.1 = j.1 + 1 then 1
    else if k.1 = 0 ∧ j.1 + 1 = m then Polynomial.X
    else 0

private lemma shiftMatrix_apply_eq_zero_of_ne (m : ℕ) (hm : 0 < m) (k j : Fin m)
    (h : k ≠ cyclePerm m hm j) :
    shiftMatrix K m k j = 0 := by
  unfold shiftMatrix
  by_cases hj : j.1 + 1 < m
  · have hkj : k.1 ≠ j.1 + 1 := by
      intro heq
      apply h
      apply Fin.ext
      simp [cyclePerm, hj, heq]
    have hjm : ¬ (j.1 + 1 = m) := by omega
    simp [hkj, hjm]
  · have hj' : j.1 + 1 = m := by omega
    have hkj : k.1 ≠ j.1 + 1 := by omega
    have hk0 : k.1 ≠ 0 := by
      intro heq
      apply h
      apply Fin.ext
      simp [cyclePerm, hj, heq]
    simp [hkj, hk0]

private lemma shiftMatrix_apply_cyclePerm (m : ℕ) (hm : 0 < m) (j : Fin m) :
    shiftMatrix K m (cyclePerm m hm j) j =
      if j.1 + 1 < m then 1 else Polynomial.X := by
  unfold shiftMatrix
  by_cases hj : j.1 + 1 < m
  · simp [cyclePerm, hj]
  · have hj' : j.1 + 1 = m := by omega
    have hm0 : (0 : ℕ) ≠ m := by omega
    simp [cyclePerm, hj', hm0]

private lemma det_shiftMatrix_ne_zero (m : ℕ) (hm : 0 < m) :
    (shiftMatrix K m).det ≠ 0 := by
  rw [Matrix.det_apply]
  have hsingle :
      (∑ π : Equiv.Perm (Fin m),
        Equiv.Perm.sign π • ∏ j : Fin m, shiftMatrix K m (π j) j) =
      Equiv.Perm.sign (cyclePerm m hm) •
        ∏ j : Fin m, shiftMatrix K m (cyclePerm m hm j) j := by
    refine Finset.sum_eq_single (cyclePerm m hm) ?_ ?_
    · intro π _ hne
      have hex : ∃ j : Fin m, π j ≠ cyclePerm m hm j := by
        by_contra hall
        push Not at hall
        exact hne (Equiv.ext hall)
      obtain ⟨j, hj⟩ := hex
      have hprod : (∏ i : Fin m, shiftMatrix K m (π i) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (shiftMatrix_apply_eq_zero_of_ne m hm (π j) j hj)
      rw [hprod, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hsingle]
  have hprod_eq :
      (∏ j : Fin m, shiftMatrix K m (cyclePerm m hm j) j) = (Polynomial.X : Polynomial K) := by
    simp_rw [shiftMatrix_apply_cyclePerm m hm]
    rw [Finset.prod_eq_single (⟨m - 1, by omega⟩ : Fin m)]
    · have hnot : ¬ (m - 1 + 1 < m) := by omega
      simp [hnot]
    · intro j _ hne
      have hlt : j.1 + 1 < m := by
        have hne' : j.1 ≠ m - 1 := fun h => hne (Fin.ext h)
        omega
      simp [hlt]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hprod_eq]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (cyclePerm m hm)) with h1 | hm1
  · rw [h1, one_smul]
    exact Polynomial.X_ne_zero
  · rw [hm1, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]
    exact neg_ne_zero.mpr Polynomial.X_ne_zero

private lemma mul_shiftMatrix_eq (m : ℕ) (hm : 0 < m)
    (hσm : ∀ a : K, (σ^[m]) a = a) (f : SkewPoly K σ) :
    SkewPoly.rightMulMatrix m f * shiftMatrix K m =
      shiftMatrix K m * (SkewPoly.rightMulMatrix m f).map (Polynomial.mapRingHom σ.toRingHom) := by
  ext k i q
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs :
      (∑ j : Fin m, SkewPoly.rightMulMatrix m f k j * shiftMatrix K m j i) =
      SkewPoly.rightMulMatrix m f k (cyclePerm m hm i) *
        shiftMatrix K m (cyclePerm m hm i) i := by
    refine Finset.sum_eq_single (cyclePerm m hm i) ?_ ?_
    · intro j _ hne
      rw [shiftMatrix_apply_eq_zero_of_ne m hm j i hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hrhs :
      (∑ j : Fin m, shiftMatrix K m k j *
        (SkewPoly.rightMulMatrix m f).map (Polynomial.mapRingHom σ.toRingHom) j i) =
      shiftMatrix K m k ((cyclePerm m hm).symm k) *
        (SkewPoly.rightMulMatrix m f).map (Polynomial.mapRingHom σ.toRingHom)
          ((cyclePerm m hm).symm k) i := by
    refine Finset.sum_eq_single ((cyclePerm m hm).symm k) ?_ ?_
    · intro j _ hne
      have hne' : k ≠ cyclePerm m hm j := by
        intro heq
        apply hne
        rw [heq, Equiv.symm_apply_apply]
      rw [shiftMatrix_apply_eq_zero_of_ne m hm k j hne', zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hlhs, hrhs]
  simp only [Matrix.map_apply, Polynomial.coe_mapRingHom]
  have hshift_i := shiftMatrix_apply_cyclePerm (K := K) m hm i
  have hshift_k : shiftMatrix K m k ((cyclePerm m hm).symm k) =
      if ((cyclePerm m hm).symm k).1 + 1 < m then 1 else Polynomial.X := by
    have := shiftMatrix_apply_cyclePerm (K := K) m hm ((cyclePerm m hm).symm k)
    simpa [Equiv.apply_symm_apply] using this
  rw [hshift_i, hshift_k]
  by_cases hi : i.1 + 1 < m
  · have hci : (cyclePerm m hm i).1 = i.1 + 1 := by simp [cyclePerm, hi]
    rw [if_pos hi, mul_one]
    by_cases hk : 0 < k.1
    · have hsk : ((cyclePerm m hm).symm k).1 = k.1 - 1 := by simp [cyclePerm, hk]
      have hsklt : ((cyclePerm m hm).symm k).1 + 1 < m := by omega
      rw [if_pos hsklt, one_mul, Polynomial.coeff_map,
        coeff_rightMulMatrix m hm, coeff_rightMulMatrix m hm]
      simp only [hci, hsk]
      have hiff : i.1 + 1 ≤ q * m + k.1 ↔ i.1 ≤ q * m + (k.1 - 1) := by omega
      by_cases hcond : i.1 ≤ q * m + (k.1 - 1)
      · rw [if_pos (hiff.mpr hcond), if_pos hcond]
        have hsub : q * m + k.1 - (i.1 + 1) = q * m + (k.1 - 1) - i.1 := by omega
        rw [hsub]
        exact Function.iterate_succ_apply' σ i.1 _
      · rw [if_neg (mt hiff.mp hcond), if_neg hcond, map_zero]
    · have hk0 : k.1 = 0 := by omega
      have hsk : ((cyclePerm m hm).symm k).1 = m - 1 := by simp [cyclePerm, hk]
      have hsknot : ¬ (((cyclePerm m hm).symm k).1 + 1 < m) := by omega
      rw [if_neg hsknot]
      cases q with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, coeff_rightMulMatrix m hm]
        simp only [hci, hk0, zero_mul, add_zero]
        rw [if_neg (by omega)]
      | succ q' =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_map,
          coeff_rightMulMatrix m hm, coeff_rightMulMatrix m hm]
        simp only [hci, hk0, hsk]
        have hiff : i.1 + 1 ≤ (q' + 1) * m + 0 ↔ i.1 ≤ q' * m + (m - 1) := by
          have : (q' + 1) * m = q' * m + m := Nat.succ_mul q' m
          omega
        by_cases hcond : i.1 ≤ q' * m + (m - 1)
        · rw [if_pos (hiff.mpr hcond), if_pos hcond]
          have hsub : (q' + 1) * m + 0 - (i.1 + 1) = q' * m + (m - 1) - i.1 := by
            have : (q' + 1) * m = q' * m + m := Nat.succ_mul q' m
            omega
          rw [hsub]
          exact Function.iterate_succ_apply' σ i.1 _
        · rw [if_neg (mt hiff.mp hcond), if_neg hcond, map_zero]
  · have hi' : i.1 = m - 1 := by omega
    have hci : (cyclePerm m hm i).1 = 0 := by simp [cyclePerm, hi]
    rw [if_neg hi]
    by_cases hk : 0 < k.1
    · have hsk : ((cyclePerm m hm).symm k).1 = k.1 - 1 := by simp [cyclePerm, hk]
      have hsklt : ((cyclePerm m hm).symm k).1 + 1 < m := by omega
      rw [if_pos hsklt, one_mul, Polynomial.coeff_map, coeff_rightMulMatrix m hm]
      simp only [hsk, hi']
      cases q with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero]
        simp only [zero_mul, zero_add]
        rw [if_neg (by omega), map_zero]
      | succ q' =>
        rw [Polynomial.coeff_mul_X, coeff_rightMulMatrix m hm]
        simp only [hci, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Function.iterate_zero, id_eq]
        have hcond : m - 1 ≤ (q' + 1) * m + (k.1 - 1) := by
          have : (q' + 1) * m = q' * m + m := Nat.succ_mul q' m
          omega
        rw [if_pos hcond]
        have hsub : (q' + 1) * m + (k.1 - 1) - (m - 1) = q' * m + k.1 := by
          have : (q' + 1) * m = q' * m + m := Nat.succ_mul q' m
          omega
        rw [hsub]
        have hm_eq : (m - 1).succ = m := by omega
        change _ = (σ (σ^[m - 1] (f.toPoly.coeff (q' * m + k.1))))
        rw [← Function.iterate_succ_apply' σ (m - 1), hm_eq, hσm]
    · have hk0 : k.1 = 0 := by omega
      have hsk : ((cyclePerm m hm).symm k).1 = m - 1 := by simp [cyclePerm, hk]
      have hsknot : ¬ (((cyclePerm m hm).symm k).1 + 1 < m) := by omega
      rw [if_neg hsknot]
      cases q with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero, Polynomial.coeff_X_mul_zero]
      | succ q' =>
        rw [Polynomial.coeff_mul_X, Polynomial.coeff_X_mul, Polynomial.coeff_map,
          coeff_rightMulMatrix m hm, coeff_rightMulMatrix m hm]
        simp only [hci, hk0, hsk, hi', Nat.zero_le, ↓reduceIte, Nat.sub_zero,
          Function.iterate_zero, id_eq]
        have hcond : m - 1 ≤ q' * m + (m - 1) := by omega
        rw [if_pos hcond, Nat.add_sub_cancel]
        have hm_eq : (m - 1).succ = m := by omega
        rw [add_zero]
        change _ = (σ (σ^[m - 1] (f.toPoly.coeff (q' * m))))
        rw [← Function.iterate_succ_apply' σ (m - 1), hm_eq, hσm]

private lemma norm_map_eq_self (m : ℕ) (hm : 0 < m)
    (hσm : ∀ a : K, (σ^[m]) a = a) (f : SkewPoly K σ) :
    (SkewPoly.norm m f).map σ.toRingHom = SkewPoly.norm m f := by
  unfold SkewPoly.norm
  have hmat := mul_shiftMatrix_eq m hm hσm f
  have hdet := congr_arg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hmapdet :
      ((SkewPoly.rightMulMatrix m f).map (Polynomial.mapRingHom σ.toRingHom)).det =
        (SkewPoly.rightMulMatrix m f).det.map σ.toRingHom := by
    simpa [Polynomial.coe_mapRingHom] using
      (RingHom.map_det (Polynomial.mapRingHom σ.toRingHom) (SkewPoly.rightMulMatrix m f)).symm
  rw [hmapdet] at hdet
  have hcomm :
      (shiftMatrix K m).det * (SkewPoly.rightMulMatrix m f).det =
        (shiftMatrix K m).det * (SkewPoly.rightMulMatrix m f).det.map σ.toRingHom := by
    rw [mul_comm, hdet]
  exact (mul_left_cancel₀ (det_shiftMatrix_ne_zero m hm) hcomm).symm

private lemma coeff_embed (m : ℕ) (hm : 0 < m) (p : Polynomial K) (k : ℕ) :
    (SkewPoly.embed (σ := σ) m p).toPoly.coeff k =
      if m ∣ k then p.coeff (k / m) else 0 := by
  unfold SkewPoly.embed
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hdvd : m ∣ k
  · rw [if_pos hdvd]
    by_cases hmem : k / m ∈ p.support
    · rw [Finset.sum_eq_single (k / m)]
      · rw [if_pos (Nat.div_mul_cancel hdvd)]
      · intro q _ hne
        rw [if_neg]
        intro heq
        apply hne
        have : q * m / m = k / m := congr_arg (· / m) heq
        rwa [Nat.mul_div_cancel _ hm] at this
      · intro hnot; exact absurd hmem hnot
    · rw [Polynomial.mem_support_iff, not_not] at hmem
      rw [hmem]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [if_neg]
      intro heq
      have hqeq : q = k / m := by
        have : q * m / m = k / m := congr_arg (· / m) heq
        rwa [Nat.mul_div_cancel _ hm] at this
      subst hqeq
      exact Polynomial.mem_support_iff.mp hq hmem
  · rw [if_neg hdvd]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [if_neg]
    intro heq
    exact hdvd ⟨q, by linarith⟩

private lemma embed_mul_comm (m : ℕ) (hm : 0 < m) (hσm : ∀ a : K, (σ^[m]) a = a)
    (p : Polynomial K) (hp : ∀ k : ℕ, σ (p.coeff k) = p.coeff k) (g : SkewPoly K σ) :
    SkewPoly.embed (σ := σ) m p * g = g * SkewPoly.embed (σ := σ) m p := by
  apply congr_arg SkewPoly.mk
  ext n
  change (∑ i ∈ (SkewPoly.embed (σ := σ) m p).toPoly.support, ∑ j ∈ g.toPoly.support,
    Polynomial.monomial (i + j)
      ((SkewPoly.embed (σ := σ) m p).toPoly.coeff i * (σ^[i]) (g.toPoly.coeff j))).coeff n =
    (∑ j ∈ g.toPoly.support, ∑ i ∈ (SkewPoly.embed (σ := σ) m p).toPoly.support,
      Polynomial.monomial (j + i)
        (g.toPoly.coeff j * (σ^[j]) ((SkewPoly.embed (σ := σ) m p).toPoly.coeff i))).coeff n
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm i j]
  by_cases h : j + i = n
  · rw [if_pos h, if_pos h, coeff_embed m hm]
    by_cases hdvd : m ∣ i
    · rw [if_pos hdvd]
      obtain ⟨q, rfl⟩ := hdvd
      rw [mul_comm m q, iterate_mul_eq_self hσm q,
        iterate_eq_of_fixed (hp _) j, mul_comm]
    · rw [if_neg hdvd, zero_mul, iterate_map_zero, mul_zero]
  · rw [if_neg h, if_neg h]

end OMA.P_mo_140892

theorem OMA.solution : type_of% @OMA.S_mo_140892.main := by
  intro K _ σ m hm hσm f
  have hmap := OMA.P_mo_140892.norm_map_eq_self m hm hσm f
  have hcoeff : ∀ k : ℕ, σ ((SkewPoly.norm m f).coeff k) = (SkewPoly.norm m f).coeff k := by
    intro k
    have hk := congr_arg (fun p => Polynomial.coeff p k) hmap
    simpa [Polynomial.coeff_map] using hk
  exact ⟨hcoeff, OMA.P_mo_140892.embed_mul_comm m hm hσm (SkewPoly.norm m f) hcoeff⟩
