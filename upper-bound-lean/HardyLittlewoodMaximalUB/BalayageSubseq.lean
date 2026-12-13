module

public import HardyLittlewoodMaximalUB.BalayageTailConv


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

theorem obstacleW_subseq_limit {rhs : ℝ × ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) rhs)
    (hsupp : HasCompactSupport rhs) (hrhs0 : ∀ x, 0 ≤ rhs x) :
    ∃ (u₀ : ℝ × ℝ → ℝ) (M_V C_Lip : ℝ),
      0 ≤ M_V ∧ 0 ≤ C_Lip ∧
      (∀ x, 0 ≤ u₀ x ∧ u₀ x ≤ M_V) ∧
      (∀ x y, |u₀ y - u₀ x| ≤ C_Lip * ‖y - x‖) ∧
      volume {x : ℝ × ℝ | 0 < u₀ x} ≤ ENNReal.ofReal (∫ y : ℝ × ℝ, rhs y) ∧
      (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        (∫ x : ℝ × ℝ, u₀ x * aOp φ x.1 x.2) + ∫ x : ℝ × ℝ, (rhs x - 1) * φ x ≤ 0) := by
  obtain ⟨C_Lip, Mrhs, hCLip0, hMrhs0, hrhsM, hrhs_adm, hLip⟩ :=
    obstacleW_unif_lip hcd hsupp hrhs0
  let I_r : ℝ := ∫ y : ℝ × ℝ, rhs y
  let M_V : ℝ := 2 * Mrhs + cInfDecay * tailConst * I_r
  have hMV0 : 0 ≤ M_V := add_nonneg (by linarith)
    (mul_nonneg (mul_nonneg cInfDecay_pos.le tailConst_pos.le) (integral_nonneg hrhs0))
  let ε : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp [ε]; positivity
  have hε_le1 : ∀ k, ε k ≤ 1 := fun k => by
    dsimp [ε]; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hε_tend0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε_tend : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε
    hε_tend0 (Filter.Eventually.of_forall hε_pos)
  choose n_k hn_k using fun k : ℕ =>
    obstacleW_pigeonhole (hε_pos k) (hε_le1 k) hMrhs0 hrhs_adm hrhs0 hrhsM
  let wSeq : ℕ → ℝ × ℝ → ℝ := fun k x => obstacleW (ε k) rhs (n_k k) x
  have hw0 : ∀ k x, 0 ≤ wSeq k x := fun k x => obstacleW_nonneg (ε k) rhs (n_k k) x
  have hwM : ∀ k x, wSeq k x ≤ M_V := fun k x =>
    obstacleW_le_uniform (hε_pos k) (hε_le1 k) hMrhs0 hrhs_adm hrhs0 hrhsM (n_k k) x
  have hw_lip : ∀ k x y, |wSeq k y - wSeq k x| ≤ C_Lip * ‖y - x‖ := fun k x y =>
    hLip (ε k) (hε_pos k) (hε_le1 k) (n_k k) x y
  have hw_vol : ∀ k, volume {x : ℝ × ℝ | 0 < wSeq k x} ≤ ENNReal.ofReal I_r := fun k =>
    volume_obstacleW_pos_le (hε_pos k) hrhs_adm hrhs0 (n_k k)
  obtain ⟨q, hq⟩ := exists_surjective_nat (ℚ × ℚ)
  let : CompactSpace (Set.Icc (0 : ℝ) M_V) := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : ℕ → (ℕ → Set.Icc (0 : ℝ) M_V) := fun k i =>
    ⟨wSeq k ((q i).1, (q i).2), ⟨hw0 k _, hwM k _⟩⟩
  obtain ⟨l, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.tendsto_subseq (fun k => Set.mem_univ (F k))
  have hq_conv : ∀ i : ℕ, Tendsto (fun m => wSeq (ψ m) ((q i).1, (q i).2)) atTop (𝓝 (l i : ℝ)) :=
    fun i => continuous_subtype_val.continuousAt.tendsto.comp ((continuous_apply i).continuousAt.tendsto.comp hψ_lim)
  have hcauchy : ∀ x : ℝ × ℝ, CauchySeq (fun m => wSeq (ψ m) x) := fun x => by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    let r : ℝ := δ / (3 * (C_Lip + 1))
    have hr : 0 < r := by positivity
    obtain ⟨q1, hq1_lo, hq1_hi⟩ := exists_rat_btwn (show x.1 - r < x.1 + r by linarith)
    obtain ⟨q2, hq2_lo, hq2_hi⟩ := exists_rat_btwn (show x.2 - r < x.2 + r by linarith)
    let p : ℝ × ℝ := ((q1 : ℝ), (q2 : ℝ))
    have hpx : ‖p - x‖ ≤ r := by
      rw [Prod.norm_def]
      refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)
      · change -r ≤ (q1 : ℝ) - x.1; linarith
      · change (q1 : ℝ) - x.1 ≤ r; linarith
      · change -r ≤ (q2 : ℝ) - x.2; linarith
      · change (q2 : ℝ) - x.2 ≤ r; linarith
    obtain ⟨i, hi⟩ := hq (q1, q2)
    have hci : CauchySeq (fun m => wSeq (ψ m) p) := by
      have hp_eq : (((q i).1 : ℝ), ((q i).2 : ℝ)) = p := by
        simp [p, hi]
      have hconv' : Tendsto (fun m => wSeq (ψ m) p) atTop (𝓝 (l i : ℝ)) :=
        hp_eq ▸ hq_conv i
      exact hconv'.cauchySeq
    rw [Metric.cauchySeq_iff] at hci
    obtain ⟨N, hN⟩ := hci (δ / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := hw_lip (ψ m) x p
    rw [abs_sub_comm] at h1
    have h2 := hN m hm n hn
    rw [Real.dist_eq] at h2
    have h3 := hw_lip (ψ n) x p
    have hCr : C_Lip * ‖p - x‖ ≤ δ / 3 := by
      calc C_Lip * ‖p - x‖ ≤ C_Lip * r := mul_le_mul_of_nonneg_left hpx hCLip0
        _ ≤ (C_Lip + 1) * (δ / (3 * (C_Lip + 1))) := mul_le_mul_of_nonneg_right (by linarith) hr.le
        _ = δ / 3 := by
            have hpos : C_Lip + 1 ≠ 0 := by linarith
            field_simp [hpos]
    linarith [abs_sub_le (wSeq (ψ m) x) (wSeq (ψ m) p) (wSeq (ψ n) x),
      abs_sub_le (wSeq (ψ m) p) (wSeq (ψ n) p) (wSeq (ψ n) x)]
  choose u₀ hu_tend using fun x : ℝ × ℝ => cauchySeq_tendsto_of_complete (hcauchy x)
  have hu_bd : ∀ x, 0 ≤ u₀ x ∧ u₀ x ≤ M_V := fun x => ⟨
    ge_of_tendsto (hu_tend x) (Filter.Eventually.of_forall fun m => hw0 (ψ m) x),
    le_of_tendsto (hu_tend x) (Filter.Eventually.of_forall fun m => hwM (ψ m) x)⟩
  have hu_lip : ∀ x y, |u₀ y - u₀ x| ≤ C_Lip * ‖y - x‖ := fun x y => by
    have ht : Tendsto (fun m => |wSeq (ψ m) y - wSeq (ψ m) x|) atTop (𝓝 |u₀ y - u₀ x|) :=
      ((hu_tend y).sub (hu_tend x)).abs
    exact le_of_tendsto ht (Filter.Eventually.of_forall fun m => hw_lip (ψ m) x y)
  have hu_cont : Continuous u₀ := continuous_iff_continuousAt.mpr fun x =>
    Metric.continuousAt_iff.mpr fun δ hδ => ⟨δ / (C_Lip + 1), by positivity, fun {y} hy => by
      rw [Real.dist_eq]; rw [dist_eq_norm] at hy
      calc |u₀ y - u₀ x| ≤ C_Lip * ‖y - x‖ := hu_lip x y
        _ < (C_Lip + 1) * (δ / (C_Lip + 1)) := by
            have h1 : C_Lip * ‖y - x‖ ≤ (C_Lip + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            have h2 : (C_Lip + 1) * ‖y - x‖ < (C_Lip + 1) * (δ / (C_Lip + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
            linarith
        _ = δ := by
            have hpos : C_Lip + 1 ≠ 0 := by linarith
            field_simp [hpos]⟩
  have hu_vol : volume {x : ℝ × ℝ | 0 < u₀ x} ≤ ENNReal.ofReal I_r := by
    let T : ℕ → Set (ℝ × ℝ) := fun N => ⋂ m ∈ Set.Ici N, {x : ℝ × ℝ | 0 < wSeq (ψ m) x}
    have hsub : {x : ℝ × ℝ | 0 < u₀ x} ⊆ ⋃ N : ℕ, T N := by
      intro x hx
      have hev := (hu_tend x).eventually (Ioi_mem_nhds hx)
      rw [eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr fun m hm => hN m hm⟩
    have hmono : Monotone T := fun N₁ N₂ hN x hx =>
      Set.mem_iInter₂.mpr fun m hm => Set.mem_iInter₂.mp hx m (le_trans hN hm)
    have hTN_le : ∀ N, volume (T N) ≤ ENNReal.ofReal I_r := fun N =>
      (measure_mono fun x hx => Set.mem_iInter₂.mp hx N (Set.mem_Ici.mpr le_rfl)).trans (hw_vol (ψ N))
    calc volume {x : ℝ × ℝ | 0 < u₀ x}
        ≤ volume (⋃ N : ℕ, T N) := measure_mono hsub
      _ = ⨆ N : ℕ, volume (T N) := hmono.measure_iUnion
      _ ≤ ENNReal.ofReal I_r := iSup_le hTN_le
  refine ⟨u₀, M_V, C_Lip, hMV0, hCLip0, hu_bd, hu_lip, hu_vol, ?_⟩
  intro φ hφ_cd hφ_supp hφ0
  obtain ⟨_, Mφ, _, _, hMφ0, _, hφ_adm, _, hMφ, _⟩ := contDiff_hasCompactSupport_data hφ_cd hφ_supp
  have ha_adm := aOp_contDiff_heatAdm hφ_cd hφ_supp
  have hεψ_tend : Tendsto (fun m => ε (ψ m)) atTop (𝓝[>] 0) :=
    hε_tend.comp hψ_mono.tendsto_atTop
  have hL1_tend : Tendsto (fun m => ∫ x : ℝ × ℝ,
      |(balayageP (ε (ψ m)) φ x - φ x) / tStep (ε (ψ m)) - aOp φ x.1 x.2|) atTop (𝓝 0) :=
    (balayageP_sub_div_tStep_tendsto_aOp hφ_cd hφ_supp).comp hεψ_tend
  have hu_ae_tend : Tendsto (fun m => ∫ x : ℝ × ℝ, |wSeq (ψ m) x - u₀ x| * |aOp φ x.1 x.2|) atTop (𝓝 0) := by
    have hm_int : ∀ m : ℕ, AEStronglyMeasurable
        (fun x : ℝ × ℝ => |wSeq (ψ m) x - u₀ x| * |aOp φ x.1 x.2|) volume := fun m =>
      (((obstacleW_heatAdm (hε_pos (ψ m)) hrhs_adm hrhs0 (n_k (ψ m))).1.sub hu_cont).abs.mul
        ha_adm.1.abs).aestronglyMeasurable
    have hdom_int : Integrable (fun x : ℝ × ℝ => (2 * M_V) * |aOp φ x.1 x.2|) volume :=
      ha_adm.abs.2.1.const_mul _
    have hpt_lim : ∀ᵐ x ∂volume, Tendsto (fun m => |wSeq (ψ m) x - u₀ x| * |aOp φ x.1 x.2|) atTop (𝓝 0) :=
      Filter.Eventually.of_forall fun x => by
        have h0 : |u₀ x - u₀ x| * |aOp φ x.1 x.2| = 0 := by simp
        rw [← h0]
        exact ((hu_tend x).sub_const (u₀ x)).abs.mul_const |aOp φ x.1 x.2|
    have hint0 : (∫ _ : ℝ × ℝ, (0 : ℝ)) = 0 := integral_zero _ _
    rw [← hint0]
    exact tendsto_integral_of_dominated_convergence
      (fun x => (2 * M_V) * |aOp φ x.1 x.2|) hm_int hdom_int
      (fun m => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by
          linarith [abs_of_nonneg (hw0 (ψ m) x), hwM (ψ m) x,
            abs_of_nonneg (hu_bd x).1, (hu_bd x).2])) (abs_nonneg _))
      hpt_lim
  have hprod_tend : Tendsto (fun m => ∫ x : ℝ × ℝ,
      wSeq (ψ m) x * ((balayageP (ε (ψ m)) φ x - φ x) / tStep (ε (ψ m))))
      atTop (𝓝 (∫ x : ℝ × ℝ, u₀ x * aOp φ x.1 x.2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using (hL1_tend.const_mul M_V).add hu_ae_tend)
    refine Filter.Eventually.of_forall fun m => ?_
    let f_m : ℝ × ℝ → ℝ := fun x => wSeq (ψ m) x * ((balayageP (ε (ψ m)) φ x - φ x) / tStep (ε (ψ m)))
    let g_0 : ℝ × ℝ → ℝ := fun x => u₀ x * aOp φ x.1 x.2
    have hfm_int : Integrable f_m volume := by
      have hw_adm := obstacleW_heatAdm (hε_pos (ψ m)) hrhs_adm hrhs0 (n_k (ψ m))
      have hdiv_adm := ((balayageP_heatAdm (hε_pos (ψ m)) hφ_adm).sub hφ_adm).smul (tStep (ε (ψ m)))⁻¹
      exact (hw_adm.mul hdiv_adm).2.1.congr (Filter.Eventually.of_forall fun x => by
        dsimp [f_m]; rw [div_eq_inv_mul])
    have hg0_int : Integrable g_0 volume := (ha_adm.abs.2.1.const_mul M_V).mono'
      (hu_cont.mul ha_adm.1).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_bd x).1]
        exact mul_le_mul_of_nonneg_right (hu_bd x).2 (abs_nonneg _))
    have ht1 : Integrable (fun x => M_V * |(balayageP (ε (ψ m)) φ x - φ x) / tStep (ε (ψ m)) - aOp φ x.1 x.2|) volume :=
      ((((balayageP_heatAdm (hε_pos (ψ m)) hφ_adm).sub hφ_adm).smul (tStep (ε (ψ m)))⁻¹).sub ha_adm).abs.2.1.const_mul M_V |>.congr
        (Filter.Eventually.of_forall fun x => by dsimp; rw [div_eq_inv_mul])
    have ht2 : Integrable (fun x => |wSeq (ψ m) x - u₀ x| * |aOp φ x.1 x.2|) volume :=
      (ha_adm.abs.2.1.const_mul (2 * M_V)).mono'
        (((obstacleW_heatAdm (hε_pos (ψ m)) hrhs_adm hrhs0 (n_k (ψ m))).1.sub hu_cont).abs.mul ha_adm.1.abs).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
          exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by
            linarith [abs_of_nonneg (hw0 (ψ m) x), hwM (ψ m) x,
              abs_of_nonneg (hu_bd x).1, (hu_bd x).2])) (abs_nonneg _))
    rw [← integral_sub hfm_int hg0_int]
    calc ‖∫ x, f_m x - g_0 x‖
        ≤ ∫ x, ‖f_m x - g_0 x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (M_V * |(balayageP (ε (ψ m)) φ x - φ x) / tStep (ε (ψ m)) - aOp φ x.1 x.2| +
            |wSeq (ψ m) x - u₀ x| * |aOp φ x.1 x.2|) :=
          integral_mono (hfm_int.sub hg0_int).norm (ht1.add ht2) fun x => by
            rw [Real.norm_eq_abs]
            have hdecomp : f_m x - g_0 x =
                wSeq (ψ m) x * ((balayageP (ε (ψ m)) φ x - φ x) / tStep (ε (ψ m)) - aOp φ x.1 x.2) +
                (wSeq (ψ m) x - u₀ x) * aOp φ x.1 x.2 := by dsimp [f_m, g_0]; ring
            rw [hdecomp]
            calc |wSeq (ψ m) x * _ + _|
                ≤ |wSeq (ψ m) x| * |_| + |wSeq (ψ m) x - u₀ x| * |aOp φ x.1 x.2| := by
                  rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
              _ ≤ M_V * |_| + |wSeq (ψ m) x - u₀ x| * |aOp φ x.1 x.2| := by
                  gcongr; rw [abs_of_nonneg (hw0 (ψ m) x)]; exact hwM (ψ m) x
      _ = M_V * (∫ x, |(balayageP (ε (ψ m)) φ x - φ x) / tStep (ε (ψ m)) - aOp φ x.1 x.2|) +
            ∫ x, |wSeq (ψ m) x - u₀ x| * |aOp φ x.1 x.2| := by
          rw [integral_add ht1 ht2, integral_const_mul]
  have hpair_le : ∀ m, (∫ x : ℝ × ℝ, wSeq (ψ m) x * ((balayageP (ε (ψ m)) φ x - φ x) / tStep (ε (ψ m)))) +
      (∫ x : ℝ × ℝ, (rhs x - 1) * φ x) ≤ Mφ * ε (ψ m) * M_V * I_r := fun m =>
    hn_k (ψ m) φ hφ_adm hφ0 Mφ fun x => (le_abs_self (φ x)).trans (hMφ x)
  have hrhs_tend : Tendsto (fun m => Mφ * ε (ψ m) * M_V * I_r) atTop (𝓝 0) := by
    have h0 : Mφ * (0 : ℝ) * M_V * I_r = 0 := by ring
    simpa [h0] using (((hε_tend0.comp hψ_mono.tendsto_atTop).const_mul Mφ).mul_const M_V).mul_const I_r
  exact le_of_tendsto_of_tendsto' (hprod_tend.add_const _) hrhs_tend hpair_le

end C47aHardyLittlewoodUB
