import OMAReductions.R_Erdos686_erdos_686_variants_four_R2

-- Step Erdos686.erdos_686.variants.four.R2.H1: hypothesis H1 of reduction Erdos686.erdos_686.variants.four.R2
-- Credit: @eitan654

private lemma block_choose (n k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, (n + i)) = k.factorial * (n + k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.ascFactorial_succ]
    ring

private lemma choose_ratio_eq (n d k : ℕ) :
    ((n + d + k).choose k : ℝ) / ((n + k).choose k : ℝ) =
      ∏ i ∈ Finset.Icc 1 k, ((n + d + i : ℝ) / (n + i : ℝ)) := by
  have h1 : (∏ i ∈ Finset.Icc 1 k, ((n + d + i : ℕ) : ℝ)) =
      (k.factorial : ℝ) * ((n + d + k).choose k : ℝ) := by
    exact_mod_cast block_choose (n + d) k
  have h2 : (∏ i ∈ Finset.Icc 1 k, ((n + i : ℕ) : ℝ)) =
      (k.factorial : ℝ) * ((n + k).choose k : ℝ) := by
    exact_mod_cast block_choose n k
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [Finset.prod_div_distrib]
  have h1' : (∏ i ∈ Finset.Icc 1 k, ((n : ℝ) + (d : ℝ) + (i : ℝ))) =
      (k.factorial : ℝ) * ((n + d + k).choose k : ℝ) := by
    simpa [Nat.cast_add] using h1
  have h2' : (∏ i ∈ Finset.Icc 1 k, ((n : ℝ) + (i : ℝ))) =
      (k.factorial : ℝ) * ((n + k).choose k : ℝ) := by
    simpa [Nat.cast_add] using h2
  rw [h1', h2', mul_div_mul_left _ _ hfac]

private lemma one_add_quad_le_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    1 + (k : ℝ) * x + ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2 ≤ (1 + x) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hcoeff : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      cases k with
      | zero => norm_num
      | succ m =>
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        push_cast
        nlinarith only [this]
    have hx3 : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 3 := by positivity
    have hstep : (1 + (k : ℝ) * x + ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2) * (1 + x) ≤
        (1 + x) ^ k * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
    have hdiff : (1 + (k : ℝ) * x + ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2) * (1 + x) -
        (1 + ((k + 1 : ℕ) : ℝ) * x +
          (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * x ^ 2) =
        ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 3 := by
      push_cast
      ring
    calc 1 + ((k + 1 : ℕ) : ℝ) * x +
          (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * x ^ 2
        ≤ (1 + (k : ℝ) * x + ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2) * (1 + x) := by linarith
      _ ≤ (1 + x) ^ k * (1 + x) := hstep
      _ = (1 + x) ^ (k + 1) := (pow_succ (1 + x) k).symm

private lemma rpow_inv_pow (k : ℕ) (hk : k ≠ 0) :
    ((4 : ℝ) ^ (1 / (k : ℝ))) ^ k = 4 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [one_div_mul_cancel hk', Real.rpow_one]

private lemma prod_reflect_Icc (k : ℕ) (f : ℕ → ℝ) :
    ∏ i ∈ Finset.Icc 1 k, f (k + 1 - i) = ∏ i ∈ Finset.Icc 1 k, f i := by
  refine Finset.prod_nbij (fun i => k + 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
    dsimp only at hij
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi
    refine ⟨k + 1 - i, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · dsimp only
      omega
  · intro i _
    rfl

private lemma c_bounds {k : ℕ} (hk : 5 ≤ k) :
    let c : ℝ := (4 : ℝ) ^ (1 / (k : ℝ)) - 1
    0 < c ∧ c < 1 / 3 ∧ c < 2 / (k : ℝ) ∧ (1 + c) ^ k = 4 := by
  dsimp only
  set c : ℝ := (4 : ℝ) ^ (1 / (k : ℝ)) - 1
  have hk_ne : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h4pow : (1 + c) ^ k = 4 := by
    have : 1 + c = (4 : ℝ) ^ (1 / (k : ℝ)) := by ring
    rw [this, rpow_inv_pow k hk_ne]
  have hc_pos : 0 < c := by
    have h1 : (1 : ℝ) < (4 : ℝ) ^ (1 / (k : ℝ)) :=
      Real.one_lt_rpow (by norm_num) (by positivity)
    linarith
  have hc_lt_third : c < 1 / 3 := by
    have h4lt : (4 : ℝ) < (4 / 3 : ℝ) ^ k := by
      have h5 : (4 : ℝ) < (4 / 3 : ℝ) ^ 5 := by norm_num
      exact lt_of_lt_of_le h5 (pow_le_pow_right₀ (by norm_num) hk)
    have hlt : 1 + c < 4 / 3 := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hge k
      linarith
    linarith
  have hc_lt_two_div : c < 2 / (k : ℝ) := by
    have hquad := one_add_quad_le_pow (by positivity : (0 : ℝ) ≤ 2 / (k : ℝ)) k
    have h4lt : (4 : ℝ) < (1 + 2 / (k : ℝ)) ^ k := by
      have hsimp : 1 + (k : ℝ) * (2 / (k : ℝ)) +
          ((k : ℝ) * ((k : ℝ) - 1) / 2) * (2 / (k : ℝ)) ^ 2 =
          3 + 2 * ((k : ℝ) - 1) / (k : ℝ) := by
        field_simp
        ring
      have hlb : (1 : ℝ) < 2 * ((k : ℝ) - 1) / (k : ℝ) := by
        rw [lt_div_iff₀ hk_pos]
        linarith
      linarith
    have hlt : 1 + c < 1 + 2 / (k : ℝ) := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + 2 / (k : ℝ)) hge k
      linarith
    linarith
  exact ⟨hc_pos, hc_lt_third, hc_lt_two_div, h4pow⟩

private lemma t_sq_lt {k i : ℕ} {m : ℝ} (hk : (5 : ℝ) ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hm : (k : ℝ) ^ 2 / 2 < m) :
    (((k : ℝ) + 1) / 2 - (i : ℝ)) ^ 2 < (k : ℝ) ^ 2 / 4 ∧
    0 < m ^ 2 - (((k : ℝ) + 1) / 2 - (i : ℝ)) ^ 2 := by
  have hi1' : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hik' : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
  have ht : (((k : ℝ) + 1) / 2 - (i : ℝ)) ^ 2 < (k : ℝ) ^ 2 / 4 := by
    nlinarith only [hi1', hik', hk]
  have hm_gt_k : (k : ℝ) / 2 < m := by nlinarith only [hm, hk]
  have hm2 : (k : ℝ) ^ 2 / 4 < m ^ 2 := by nlinarith only [hm_gt_k, hk]
  exact ⟨ht, by linarith⟩

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R2.H1 := by
  intro k d hk hkd
  dsimp only
  set c : ℝ := (4 : ℝ) ^ (1 / (k : ℝ)) - 1 with hc_def
  set x0 : ℝ := (d : ℝ) / c - ((k : ℝ) + 1) / 2 with hx0_def
  set n : ℕ := ⌈x0⌉₊ with hn_def
  have hk_ne : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkd_r : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hk_pos hkd_r
  obtain ⟨hc_pos, hc_lt_third, hc_lt_two_div, h4pow⟩ := c_bounds hk
  have hdc_gt : (k : ℝ) ^ 2 / 2 < (d : ℝ) / c := by
    rw [lt_div_iff₀ hc_pos]
    have h1 : (k : ℝ) ^ 2 / 2 * c < (k : ℝ) ^ 2 / 2 * (2 / (k : ℝ)) :=
      mul_lt_mul_of_pos_left hc_lt_two_div (by positivity)
    have h2 : (k : ℝ) ^ 2 / 2 * (2 / (k : ℝ)) = (k : ℝ) := by field_simp
    linarith
  have hx0_pos : 0 < x0 := by
    rw [hx0_def]
    nlinarith only [hdc_gt, hk_ge5]
  have hn_ge : x0 ≤ (n : ℝ) := Nat.le_ceil x0
  have hn_lt : (n : ℝ) < x0 + 1 := Nat.ceil_lt_add_one hx0_pos.le
  set m : ℝ := (n : ℝ) + ((k : ℝ) + 1) / 2 with hm_def
  have hm_ge : (d : ℝ) / c ≤ m := by linarith
  have hm_lt : m < (d : ℝ) / c + 1 := by linarith
  have hm_gt : (k : ℝ) ^ 2 / 2 < m := lt_of_lt_of_le hdc_gt hm_ge
  have hm_pos : 0 < m := by nlinarith only [hm_gt, hk_ge5]
  set R : ℝ := ((n + d + k).choose k : ℝ) / ((n + k).choose k : ℝ) with hR_def
  have hR_eq : R = ∏ i ∈ Finset.Icc 1 k, ((n + d + i : ℝ) / (n + i : ℝ)) :=
    choose_ratio_eq n d k
  have hR_pos : 0 < R := by
    rw [hR_def]
    have h1 : 0 < (n + d + k).choose k := Nat.choose_pos (by omega)
    have h2 : 0 < (n + k).choose k := Nat.choose_pos (by omega)
    positivity
  have hR_sq : R ^ 2 = ∏ i ∈ Finset.Icc 1 k,
      (((m + (d : ℝ)) ^ 2 - (((k : ℝ) + 1) / 2 - (i : ℝ)) ^ 2) /
        (m ^ 2 - (((k : ℝ) + 1) / 2 - (i : ℝ)) ^ 2)) := by
    have h1 : R ^ 2 = (∏ i ∈ Finset.Icc 1 k, ((n + d + i : ℝ) / (n + i : ℝ))) *
        (∏ i ∈ Finset.Icc 1 k, ((n + d + (k + 1 - i : ℕ) : ℝ) / (n + (k + 1 - i : ℕ) : ℝ))) := by
      rw [sq, hR_eq, prod_reflect_Icc k (fun i => ((n + d + i : ℝ) / (n + i : ℝ)))]
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [Finset.mem_Icc] at hi
    have hcast : ((k + 1 - i : ℕ) : ℝ) = (k : ℝ) + 1 - (i : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast, hm_def, div_mul_div_comm]
    congr 1 <;> ring
  have hcard : (Finset.Icc 1 k).card = k := by simp
  have hlow : 3 < R := by
    have hR2_ge : ((1 + (d : ℝ) / m) ^ 2) ^ k ≤ R ^ 2 := by
      have hconst : ((1 + (d : ℝ) / m) ^ 2) ^ k =
          ∏ _i ∈ Finset.Icc 1 k, (1 + (d : ℝ) / m) ^ 2 := by
        rw [Finset.prod_const, hcard]
      rw [hconst, hR_sq]
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun i hi => ?_
      simp only [Finset.mem_Icc] at hi
      obtain ⟨_, hden⟩ := t_sq_lt hk_ge5 hi.1 hi.2 hm_gt
      set t : ℝ := ((k : ℝ) + 1) / 2 - (i : ℝ)
      rw [le_div_iff₀ hden]
      have hsq : (1 + (d : ℝ) / m) ^ 2 = (m + (d : ℝ)) ^ 2 / m ^ 2 := by field_simp
      rw [hsq, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < m ^ 2)]
      have hdiff : ((m + (d : ℝ)) ^ 2 - t ^ 2) * m ^ 2 - (m + (d : ℝ)) ^ 2 * (m ^ 2 - t ^ 2) =
          t ^ 2 * (2 * m * (d : ℝ) + (d : ℝ) ^ 2) := by ring
      have hnn : 0 ≤ t ^ 2 * (2 * m * (d : ℝ) + (d : ℝ) ^ 2) := by positivity
      linarith
    have hR_ge : (1 + (d : ℝ) / m) ^ k ≤ R := by
      have hsq : ((1 + (d : ℝ) / m) ^ k) ^ 2 ≤ R ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        exact hR2_ge
      nlinarith only [hsq, hR_pos, pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + (d : ℝ) / m) k]
    have hstep1 : (1 + c) * (1 - c ^ 2 / (k : ℝ)) < 1 + (d : ℝ) / m := by
      have hdm : c / (1 + c / (k : ℝ)) < (d : ℝ) / m := by
        rw [div_lt_div_iff₀ (by positivity) hm_pos]
        have hcm : c * m < (d : ℝ) + c := by
          have hc_ne : c ≠ 0 := hc_pos.ne'
          have := mul_lt_mul_of_pos_left hm_lt hc_pos
          have hcancel : c * ((d : ℝ) / c + 1) = (d : ℝ) + c := by
            field_simp [hc_ne]
          linarith
        have hck : c ≤ (d : ℝ) * (c / (k : ℝ)) := by
          rw [← mul_div_assoc, le_div_iff₀ hk_pos]
          nlinarith only [hkd_r, hc_pos]
        linarith
      have halg : (1 + c) * (1 - c ^ 2 / (k : ℝ)) ≤ 1 + c / (1 + c / (k : ℝ)) := by
        have hpos : 0 < 1 + c / (k : ℝ) := by positivity
        rw [show 1 + c / (1 + c / (k : ℝ)) = (1 + c / (k : ℝ) + c) / (1 + c / (k : ℝ)) by
          rw [add_div, div_self hpos.ne']]
        rw [le_div_iff₀ hpos]
        have hdiff : (1 + c / (k : ℝ) + c) - (1 + c) * (1 - c ^ 2 / (k : ℝ)) * (1 + c / (k : ℝ)) =
            (c ^ 2 / (k : ℝ)) * (c + c / (k : ℝ) + c ^ 2 / (k : ℝ)) := by ring
        have hnn : 0 ≤ (c ^ 2 / (k : ℝ)) * (c + c / (k : ℝ) + c ^ 2 / (k : ℝ)) := by positivity
        linarith
      linarith
    have hc2k_le : c ^ 2 / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]
      nlinarith only [hc_pos, hc_lt_third, hk_ge5]
    have hbern : 1 - c ^ 2 ≤ (1 - c ^ 2 / (k : ℝ)) ^ k := by
      have h1 : -(2 : ℝ) ≤ -(c ^ 2 / (k : ℝ)) := by linarith
      have h2 := one_add_mul_le_pow h1 k
      have h3 : 1 + (k : ℝ) * -(c ^ 2 / (k : ℝ)) = 1 - c ^ 2 := by
        field_simp
        ring
      have h4 : (1 + -(c ^ 2 / (k : ℝ))) ^ k = (1 - c ^ 2 / (k : ℝ)) ^ k := by ring
      linarith
    have hpow_lt : ((1 + c) * (1 - c ^ 2 / (k : ℝ))) ^ k < (1 + (d : ℝ) / m) ^ k := by
      have hnn : 0 ≤ (1 + c) * (1 - c ^ 2 / (k : ℝ)) := by nlinarith only [hc_pos, hc2k_le]
      exact pow_lt_pow_left₀ hstep1 hnn hk_ne
    have hmul : ((1 + c) * (1 - c ^ 2 / (k : ℝ))) ^ k = 4 * (1 - c ^ 2 / (k : ℝ)) ^ k := by
      rw [mul_pow, h4pow]
    nlinarith only [hR_ge, hpow_lt, hmul, hbern, hc_pos, hc_lt_third]
  have hup : R < 5 := by
    have hinv_lt : 1 / (k : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith only [hk_ge5]
    have hR2_le : R ^ 2 ≤ ((1 + c) ^ 2 / (1 - 1 / (k : ℝ) ^ 2)) ^ k := by
      have hconst : ((1 + c) ^ 2 / (1 - 1 / (k : ℝ) ^ 2)) ^ k =
          ∏ _i ∈ Finset.Icc 1 k, ((1 + c) ^ 2 / (1 - 1 / (k : ℝ) ^ 2)) := by
        rw [Finset.prod_const, hcard]
      rw [hconst, hR_sq]
      refine Finset.prod_le_prod (fun i hi => ?_) fun i hi => ?_
      · simp only [Finset.mem_Icc] at hi
        obtain ⟨_, hden⟩ := t_sq_lt hk_ge5 hi.1 hi.2 hm_gt
        have hnum : 0 ≤ (m + (d : ℝ)) ^ 2 - (((k : ℝ) + 1) / 2 - (i : ℝ)) ^ 2 := by
          nlinarith only [hden, hm_pos, hd_pos]
        exact div_nonneg hnum hden.le
      · simp only [Finset.mem_Icc] at hi
        obtain ⟨ht_bd, hden⟩ := t_sq_lt hk_ge5 hi.1 hi.2 hm_gt
        set t : ℝ := ((k : ℝ) + 1) / 2 - (i : ℝ)
        have h1k : 0 < 1 - 1 / (k : ℝ) ^ 2 := by linarith
        have hmd : m + (d : ℝ) ≤ (1 + c) * m := by
          have : (d : ℝ) ≤ m * c := (div_le_iff₀ hc_pos).mp hm_ge
          linarith
        have htm : t ^ 2 ≤ m ^ 2 / (k : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by positivity : 0 < (k : ℝ) ^ 2)]
          have hm2 : (k : ℝ) ^ 4 / 4 < m ^ 2 := by nlinarith only [hm_gt, hk_ge5]
          nlinarith only [ht_bd, hm2, hk_ge5]
        have hden_ge : m ^ 2 * (1 - 1 / (k : ℝ) ^ 2) ≤ m ^ 2 - t ^ 2 := by
          have : m ^ 2 * (1 - 1 / (k : ℝ) ^ 2) = m ^ 2 - m ^ 2 / (k : ℝ) ^ 2 := by ring
          linarith
        rw [div_le_div_iff₀ hden h1k]
        have hnum_le : (m + (d : ℝ)) ^ 2 - t ^ 2 ≤ (1 + c) ^ 2 * m ^ 2 := by
          nlinarith only [hmd, hm_pos, hd_pos, hc_pos, sq_nonneg t]
        calc ((m + (d : ℝ)) ^ 2 - t ^ 2) * (1 - 1 / (k : ℝ) ^ 2)
            ≤ ((1 + c) ^ 2 * m ^ 2) * (1 - 1 / (k : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hnum_le h1k.le
          _ = (1 + c) ^ 2 * (m ^ 2 * (1 - 1 / (k : ℝ) ^ 2)) := by ring
          _ ≤ (1 + c) ^ 2 * (m ^ 2 - t ^ 2) :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have hbern2 : 1 - 1 / (k : ℝ) ≤ (1 - 1 / (k : ℝ) ^ 2) ^ k := by
      have h1 : -(2 : ℝ) ≤ -(1 / (k : ℝ) ^ 2) := by linarith
      have h2 := one_add_mul_le_pow h1 k
      have h3 : 1 + (k : ℝ) * -(1 / (k : ℝ) ^ 2) = 1 - 1 / (k : ℝ) := by
        field_simp
        ring
      have h4 : (1 + -(1 / (k : ℝ) ^ 2)) ^ k = (1 - 1 / (k : ℝ) ^ 2) ^ k := by ring
      linarith
    have h45 : (4 : ℝ) / 5 ≤ (1 - 1 / (k : ℝ) ^ 2) ^ k := by
      have : 1 / (k : ℝ) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ hk_pos (by norm_num)]
        linarith
      linarith
    have hpow_eq : ((1 + c) ^ 2 / (1 - 1 / (k : ℝ) ^ 2)) ^ k =
        16 / (1 - 1 / (k : ℝ) ^ 2) ^ k := by
      rw [div_pow, ← pow_mul, mul_comm, pow_mul, h4pow]
      norm_num
    have hR2_lt : R ^ 2 < 25 := by
      rw [hpow_eq] at hR2_le
      have hdiv : 16 / (1 - 1 / (k : ℝ) ^ 2) ^ k ≤ 20 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    nlinarith only [hR2_lt, hR_pos]
  have hch_pos : (0 : ℝ) < ((n + k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left k n)
  constructor
  · have : (3 : ℝ) * ((n + k).choose k : ℝ) < ((n + d + k).choose k : ℝ) := by
      rwa [hR_def, lt_div_iff₀ hch_pos] at hlow
    exact_mod_cast this
  · have : ((n + d + k).choose k : ℝ) < (5 : ℝ) * ((n + k).choose k : ℝ) := by
      rwa [hR_def, div_lt_iff₀ hch_pos] at hup
    exact_mod_cast this
