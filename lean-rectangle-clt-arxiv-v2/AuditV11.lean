import SharpV9.Path
import SharpV9.Calibration
import SharpV9.Entropy
import SharpV9.Rate
import SharpV9.Bridge
import SharpV9.Main
import SharpV9.Derivative
import SharpV9.Standardize
import SharpV9.Subexp
import SharpV9.Endpoints
import SharpV9.Cutoff
import SharpV9.Kernels
import SharpV9.Polynomial
import SharpV9.Combined
import SharpV9.Projection
import SharpV9.ProjectionMoments
import SharpV9.Variational
import SharpV9.Ridge
import SharpV9.Resolvent
import SharpV9.Heat
import SharpV9.Partition
import SharpV9.Uniform
import SharpV9.Seed
import SharpV9.CommonShift
import SharpV9.ShiftReduction
import SharpV9.Group
import SharpV9.Shell
import SharpV9.GroupLaw
import SharpV9.FixedPoint
import SharpV9.Window
import SharpV9.Density
import SharpV9.Logistic
import SharpV9.Mixture
import SharpV9.Smoothing
import SharpV9.Ratio
import SharpV9.Marginal
import SharpV9.Regular
import SharpV9.Actual
import SharpV9.KernelCalc
import SharpV9.Movement
import SharpV9.Remainder
import SharpV9.Value
import SharpV9.Raw
import SharpV9.Link
import SharpV9.Time
import SharpV9.Continuous
import SharpV9.Selector
import SharpV9.Continuity
import SharpV9.Gradient
import SharpV9.MaskIntegral
import SharpV9.Hessian
import SharpV9.Inverse
import SharpV9.Solution
import SharpV9.Curve
import SharpV9.Envelope
import SharpV9.HeatTime
import SharpV9.Moving
import SharpV9.DensityTime
import SharpV9.ResponseTime
import SharpV9.Damping
import SharpV9.Motion
import SharpV9.SelectorDiff
import SharpV9.Slope
import SharpV9.Regroup
import SharpV9.Center
import SharpV9.Taylor
import SharpV9.RowTaylor
import SharpV9.Covariance
import SharpV9.Copy
import SharpV9.Integrate
import SharpV9.Point
import SharpV9.Energy
import SharpV9.Average
import SharpV9.Drift
import SharpV9.QGradient
import SharpV9.Upper
import SharpV9.Second
import SharpV9.Full
import SharpV9.FlowActual
import SharpV9.Regularity
import SharpV9.Estimates
import SharpV9.TraceLoss
import SharpV9.Stein
import SharpV9.Tilt
import SharpV9.Moment
import SharpV9.Late
import SharpV9.Peak
import SharpV9.Broad
import SharpV9.Early
import SharpV9.EarlyMean
import SharpV9.RegBound
import SharpV9.LocalDrift
import SharpV9.Pair
import SharpV9.PairBound
import SharpV9.CovScore
import SharpV9.CovWindow
import SharpV9.FixedDrift
import SharpV9.DriftLaw
import SharpV9.MeanSplit
import SharpV9.GroupDrift
import SharpV9.InnerDrift
import SharpV9.Bernstein
import SharpV9.DriftTime
import SharpV9.PairVariance
import SharpV9.PairMGF
import SharpV9.Simultaneous
import SharpV9.DriftBudget
import SharpV9.GroupAverage
import SharpV9.TubeWindow
import SharpV9.EdgeCenter
import SharpV9.EdgeGamma
import SharpV9.EdgeCoordinates
import SharpV9.SmoothEdge
import SharpV9.Spatial
import SharpV9.AbsoluteLaw
import SharpV9.FaceMarginal
import SharpV9.ResponseEnergy
import SharpV9.AbsoluteGroup
import SharpV9.FourthTilt
import SharpV9.ResponseShift
import SharpV9.ScalarDecay
import SharpV9.AbsoluteTime
import SharpV9.ResponseCompare
import SharpV9.ScalarWindow
import SharpV9.ScoreFourth
import SharpV9.BaseCurvature
import SharpV9.BroadScalar
import SharpV9.GaussianFourth
import SharpV9.QuadraticWindow
import SharpV9.ConditionFourth
import SharpV9.ResponseDrift
import SharpV9.UnifiedLoss
import SharpV9.WindowMoments
import SharpV9.CurvatureTransfer
import SharpV9.ScoreJensen
import SharpV9.UnifiedMean
import SharpV9.WeightedCauchy
import SharpV9.ConditionalLoss
import SharpV9.WeightSecond
import SharpV9.FaceSecond
import SharpV9.UnifiedIntegral
import SharpV9.DensityHessian
import SharpV9.RawEnergy
import SharpV9.EnergyUpper
import SharpV9.CurvatureCS
import SharpV9.ScoreVariation
import SharpV9.FormStability
import SharpV9.ShareChange
import SharpV9.TiltVariational
import SharpV9.TiltIntegral
import SharpV9.CoreCalc
import SharpV9.WeightedIBP
import SharpV9.CoreBochner
import SharpV9.TiltModel
import SharpV9.ModelEnergy
import SharpV9.ModelCross
import SharpV9.TiltSquare
import SharpV9.ScoreApprox
import SharpV9.TiltSpace
import SharpV9.TiltGenerator
import SharpV9.TiltLiouville
import SharpV9.WeakGradient
import SharpV9.TiltLebesgue
import SharpV9.MollifyLaw
import SharpV9.SmoothDensity
import SharpV9.StationaryFlux
import SharpV9.TiltCutoff
import SharpV9.ScaleCutoff
import SharpV9.WeakLimit
import SharpV9.MovingBound
import SharpV9.ApproxKernel
import SharpV9.CompactLimit
import SharpV9.MollifiedLimits
import SharpV9.Revision
import SharpV9.Unconditional
import SharpV9.Transfers
import SharpV9.Printed
import SharpV9.PairMinimum
import RectangleCLTArxivV1
import Lean.Util.CollectAxioms
import Lean.Elab.Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[
    ``SharpV9.increment,
    ``SharpV9.middle,
    ``SharpV9.join,
    ``SharpV9.face_powers,
    ``SharpV9.complementary,
    ``SharpV9.join_of_derivative_bounds,
    ``SharpV9.Damped.increment,
    ``SharpV9.SignedComparisons.outer,
    ``SharpV9.shell_inclusion,
    ``SharpV9.remove_floor,
    ``SharpV9.kernel_mass,
    ``SharpV9.calibrated_kernel,
    ``SharpV9.smooth_cost,
    ``SharpV9.upgrade,
    ``SharpV9.seeded_of_outer,
    ``SharpV9.boundary_of_outer,
    ``SharpV9.theorem_one_of_H1,
    ``SharpV9.corollary_one_of_H1,
    ``SharpV9.proposition_one,
    ``SharpV9.sharpBound_of_H1,
    ``SharpV9.sharpConstant_pos,
    ``SharpV9.standardize,
    ``SharpV9.marginal,
    ``SharpV9.one_le_subexpCoefficient,
    ``SharpV9.subexp_of_sharp,
    ``SharpV9.corollary_two_of_sharp,
    ``SharpV9.H1_of_paths,
    ``SharpV9.sharp_of_paths,
    ``SharpV9.dimension_of_H1,
    ``SharpV9.corollary_two_of_H1,
    ``SharpV9.Poly.ratio,
    ``SharpV9.Poly.threshold_ge,
    ``SharpV9.Poly.cutoff_first_term,
    ``SharpV9.Poly.cutoff_covariance_term_le,
    ``SharpV9.Poly.cutoff_threshold_rate_le,
    ``SharpV9.Poly.widthRate_nonneg,
    ``SharpV9.Poly.widthRate_eq,
    ``SharpV9.Poly.retained,
    ``SharpV9.Poly.good_kernel,
    ``SharpV9.Poly.kernel_bound,
    ``SharpV9.Poly.averaged,
    ``SharpV9.Poly.one_le_transferConstant,
    ``SharpV9.Poly.threshold_bound,
    ``SharpV9.Poly.envelopeConstant_pos,
    ``SharpV9.Poly.polynomial_of_sharp,
    ``SharpV9.Poly.part_i,
    ``SharpV9.Poly.EnvelopeBound.mono,
    ``SharpV9.Poly.common,
    ``SharpV9.Poly.theorem_two_of_sharp,
    ``SharpV9.Poly.theorem_two_of_H1,
    ``SharpV9.Poly.bounded_positive,
    ``SharpV9.Poly.bounded_faces,
    ``SharpV9.Poly.orlicz_positive,
    ``SharpV9.Poly.orlicz_faces,
    ``SharpV9.Poly.polynomial_positive,
    ``SharpV9.Poly.polynomial_faces,
    ``SharpV9.generator_closure,
    ``SharpV9.smooth_core,
    ``SharpV9.curvature_glb,
    ``SharpV9.curvature_nonneg,
    ``SharpV9.curvature_transfer,
    ``SharpV9.angle_bound,
    ``SharpV9.hardPair_sandwich,
    ``SharpV9.ridgeMass_measurable,
    ``SharpV9.weighted_ridge,
    ``SharpV9.row_energy,
    ``SharpV9.sym_swap,
    ``SharpV9.dual_square,
    ``SharpV9.inverse_compare,
    ``SharpV9.trace_columns,
    ``SharpV9.trace_compare,
    ``SharpV9.trace_factor,
    ``SharpV9.hessian_shift,
    ``SharpV9.heat_defect,
    ``SharpV9.trace_damping,
    ``SharpV9.signed_heat,
    ``SharpV9.kernel_bound,
    ``SharpV9.kernel_integrable,
    ``SharpV9.taylor_error,
    ``SharpV9.sign_mgf,
    ``SharpV9.log_card_lt,
    ``SharpV9.balanced_signs,
    ``SharpV9.variance_partition,
    ``SharpV9.unrestricted_of_H1,
    ``SharpV9.polynomial_of_H1,
    ``SharpV9.relocate_F,
    ``SharpV9.fixedPath_selector,
    ``SharpV9.fixed_integrable,
    ``SharpV9.seed_disintegration,
    ``SharpV9.interpolation_is_split,
    ``SharpV9.fixed_concentration,
    ``SharpV9.unseed,
    ``SharpV9.shift_probability,
    ``SharpV9.continuous_shift_probability,
    ``SharpV9.shift_cost,
    ``SharpV9.unshift,
    ``SharpV9.seed_scale,
    ``SharpV9.H1_of_shifted,
    ``SharpV9.shifted_to_H1,
    ``SharpV9.unrestricted_of_shifted,
    ``SharpV9.actual_partition,
    ``SharpV9.restrict_hyp,
    ``SharpV9.group_hyp,
    ``SharpV9.group_variance,
    ``SharpV9.group_width,
    ``SharpV9.rescale_score,
    ``SharpV9.rescale_shell,
    ``SharpV9.scaled_width,
    ``SharpV9.shell_standardized,
    ``SharpV9.group_shell,
    ``SharpV9.group_total_measurable,
    ``SharpV9.group_total_sum,
    ``SharpV9.group_total_subtype,
    ``SharpV9.groups_independent,
    ``SharpV9.group_probability,
    ``SharpV9.group_pair_law,
    ``SharpV9.closedShell_measurable,
    ``SharpV9.fixed_group_shell,
    ``SharpV9.contraction,
    ``SharpV9.solve_eq,
    ``SharpV9.solve_unique,
    ``SharpV9.solve_lipschitz,
    ``SharpV9.solve_residual,
    ``SharpV9.perturbed_continuous,
    ``SharpV9.common_speed,
    ``SharpV9.perturbed_near,
    ``SharpV9.shift_diameter,
    ``SharpV9.window_measurable,
    ``SharpV9.time_in_window,
    ``SharpV9.window_implies_shell,
    ``SharpV9.window_section,
    ``SharpV9.displaced_measurable,
    ``SharpV9.section_integral,
    ``SharpV9.displacement_window,
    ``SharpV9.group_window,
    ``SharpV9.mass_pos,
    ``SharpV9.logistic_bounds,
    ``SharpV9.weight_sum,
    ``SharpV9.weight_bounds,
    ``SharpV9.logistic_continuous,
    ``SharpV9.weight_continuous,
    ``SharpV9.model_F,
    ``SharpV9.lower_measurable,
    ``SharpV9.shift_probability_faces,
    ``SharpV9.section_integrable,
    ``SharpV9.lower_difference,
    ``SharpV9.rate_bounds,
    ``SharpV9.rate_continuous,
    ``SharpV9.rate_integrable,
    ``SharpV9.window_rate,
    ``SharpV9.weight_integrable,
    ``SharpV9.faceDensity_bounds,
    ``SharpV9.totalDensity_eq,
    ``SharpV9.joint_rate_integrable,
    ``SharpV9.window_density,
    ``SharpV9.group_density,
    ``SharpV9.mass_translate,
    ``SharpV9.weight_translate,
    ``SharpV9.density_translate,
    ``SharpV9.logSlope_diff,
    ``SharpV9.perturb_lipschitz,
    ``SharpV9.signs_continuous,
    ``SharpV9.duplicate_continuous,
    ``SharpV9.duplicate_logistic,
    ``SharpV9.weight_le_duplicate,
    ``SharpV9.signed_strip,
    ``SharpV9.scalar_continuous,
    ``SharpV9.scalar_window,
    ``SharpV9.faceDensity_scaled,
    ``SharpV9.faceDensity_gaussian,
    ``SharpV9.regularize_interval,
    ``SharpV9.slope_bound,
    ``SharpV9.perturb_bound,
    ``SharpV9.interval_density,
    ``SharpV9.share_total,
    ``SharpV9.meanShift_bound,
    ``SharpV9.weightAction_bound,
    ``SharpV9.mass_deriv,
    ``SharpV9.logistic_deriv,
    ``SharpV9.logistic_deriv_mean,
    ``SharpV9.weight_deriv,
    ``SharpV9.squeeze_logistic,
    ``SharpV9.logistic_integrable,
    ``SharpV9.move_logistic,
    ``SharpV9.move_test,
    ``SharpV9.ent_formula,
    ``SharpV9.remainder_le,
    ``SharpV9.pertTest_eq,
    ``SharpV9.correction_bound,
    ``SharpV9.faceDensity_continuous,
    ``SharpV9.correction_continuous,
    ``SharpV9.test_measurable,
    ``SharpV9.test_integrable,
    ``SharpV9.correction_expectation,
    ``SharpV9.endpoint_window,
    ``SharpV9.solve_endpoint,
    ``SharpV9.raw_probability,
    ``SharpV9.raw_split,
    ``SharpV9.raw_shell,
    ``SharpV9.input_continuous,
    ``SharpV9.input_probability,
    ``SharpV9.raw_window,
    ``SharpV9.logistic_input,
    ``SharpV9.fixed_as_test,
    ``SharpV9.shifted_as_test,
    ``SharpV9.endpoint_actual,
    ``SharpV9.Flow.bound,
    ``SharpV9.shifted_of_dynamics,
    ``SharpV9.dynamics_to_H1,
    ``SharpV9.unrestricted_of_dynamics,
    ``SharpV9.noise_integral,
    ``SharpV9.noise_continuous,
    ``SharpV9.joint_test,
    ``SharpV9.joint_density,
    ``SharpV9.joint_perturb,
    ``SharpV9.joint_correction,
    ``SharpV9.continuous_solve,
    ``SharpV9.joint_solution,
    ``SharpV9.raw_selector,
    ``SharpV9.raw_continuous,
    ``SharpV9.shiftAverage_continuous,
    ``SharpV9.input_integral,
    ``SharpV9.input_integral_continuous,
    ``SharpV9.test_norm,
    ``SharpV9.total_bound,
    ``SharpV9.pathKernel_eq,
    ``SharpV9.pathKernel_norm,
    ``SharpV9.eval_continuous,
    ``SharpV9.pathKernel_continuous,
    ``SharpV9.valuePath_continuous,
    ``SharpV9.input_selector,
    ``SharpV9.valuePath_selector,
    ``SharpV9.scoreLine_deriv,
    ``SharpV9.baseAction_continuous,
    ``SharpV9.baseAction_norm,
    ``SharpV9.weightAction_continuous,
    ``SharpV9.weightAction_norm,
    ``SharpV9.integrated_line,
    ``SharpV9.test_deriv,
    ``SharpV9.density_deriv,
    ``SharpV9.mask_ae,
    ``SharpV9.mask_measurable,
    ``SharpV9.mask_integrable,
    ``SharpV9.maskMean_deriv,
    ``SharpV9.weight_single,
    ``SharpV9.faceHessian_symm,
    ``SharpV9.weight_expand,
    ``SharpV9.action_integrable,
    ``SharpV9.faceHessian_action,
    ``SharpV9.hessian_bound,
    ``SharpV9.hessian_row,
    ``SharpV9.scaled_row,
    ``SharpV9.row_action,
    ``SharpV9.row_invertible,
    ``SharpV9.diag_pos,
    ``SharpV9.system_unit,
    ``SharpV9.response_eq,
    ``SharpV9.response_norm,
    ``SharpV9.face_damping,
    ``SharpV9.linearize_solve,
    ``SharpV9.perturb_deriv,
    ``SharpV9.response_linearization,
    ``SharpV9.solve_deriv,
    ``SharpV9.line_Lipschitz,
    ``SharpV9.tangent_deriv,
    ``SharpV9.gradValue_bound,
    ``SharpV9.test_curve,
    ``SharpV9.density_curve,
    ``SharpV9.ent_along,
    ``SharpV9.envelope_identity,
    ``SharpV9.solutionTest_deriv,
    ``SharpV9.solutionGradient_deriv,
    ``SharpV9.factor_entry,
    ``SharpV9.signs_line,
    ``SharpV9.model_translate,
    ``SharpV9.test_as_convolution,
    ``SharpV9.first_pullback,
    ``SharpV9.gradValue_deriv,
    ``SharpV9.second_pullback,
    ``SharpV9.pulled_trace,
    ``SharpV9.heat_time,
    ``SharpV9.unit_segment,
    ``SharpV9.moving_scalar,
    ``SharpV9.moving_curve,
    ``SharpV9.moving_test,
    ``SharpV9.signs_smul,
    ``SharpV9.signs_norm,
    ``SharpV9.action_both,
    ``SharpV9.density_amplitude,
    ``SharpV9.density_time,
    ``SharpV9.moving_density,
    ``SharpV9.moving_contraction,
    ``SharpV9.response_time_eq,
    ``SharpV9.moving_solution,
    ``SharpV9.pathKernel_deriv,
    ``SharpV9.path_first,
    ``SharpV9.path_second,
    ``SharpV9.path_time,
    ``SharpV9.path_damping,
    ``SharpV9.energy_nonneg,
    ``SharpV9.heat_continuous,
    ``SharpV9.maskInput_deriv,
    ``SharpV9.maskInput_continuous,
    ``SharpV9.onMask_deriv,
    ``SharpV9.compose_time,
    ``SharpV9.onMask_continuous,
    ``SharpV9.along_heat,
    ``SharpV9.maskVelocity_continuous,
    ``SharpV9.selector_deriv,
    ``SharpV9.expected_as_sum,
    ``SharpV9.valuePath_deriv,
    ``SharpV9.slope_continuous,
    ``SharpV9.slope_integrable,
    ``SharpV9.signs_mask,
    ``SharpV9.slope_mask,
    ``SharpV9.row_center,
    ``SharpV9.disabled_zero,
    ``SharpV9.regroup,
    ``SharpV9.mask_solution_continuous,
    ``SharpV9.maskTrace_continuous,
    ``SharpV9.freeze_time,
    ``SharpV9.maskRows_good,
    ``SharpV9.mask_split,
    ``SharpV9.centered_deriv,
    ``SharpV9.rowDelta_mean,
    ``SharpV9.rowDelta_copy,
    ``SharpV9.line_error,
    ``SharpV9.calibrated_error,
    ``SharpV9.line_at,
    ``SharpV9.path_line_deriv,
    ``SharpV9.maskInput_add,
    ``SharpV9.row_error,
    ``SharpV9.remainder_copy,
    ``SharpV9.signed_covariance,
    ``SharpV9.signed_product_integrable,
    ``SharpV9.quad_integral,
    ``SharpV9.common_trace,
    ``SharpV9.signed_unit,
    ``SharpV9.copy_trace_bound,
    ``SharpV9.row_continuous,
    ``SharpV9.mask_distance,
    ``SharpV9.change_continuous,
    ``SharpV9.copied_integrable,
    ``SharpV9.remainder_integral,
    ``SharpV9.heat_combine,
    ``SharpV9.row_section,
    ``SharpV9.pointwise_first,
    ``SharpV9.diag_formula,
    ``SharpV9.traceEnergy_continuous,
    ``SharpV9.maskEnergy_continuous,
    ``SharpV9.averaged_energy_nonneg,
    ``SharpV9.integrate_damping,
    ``SharpV9.maskCost_continuous,
    ``SharpV9.first_on_mask,
    ``SharpV9.finite_damping,
    ``SharpV9.averaged_first,
    ``SharpV9.driftChange_continuous,
    ``SharpV9.driftTerm_eq,
    ``SharpV9.driftMean_split,
    ``SharpV9.drift_copy,
    ``SharpV9.totalGradient_dot,
    ``SharpV9.totalGradient_deriv,
    ``SharpV9.totalGradient_bound,
    ``SharpV9.totalGradient_continuous,
    ``SharpV9.drift_good,
    ``SharpV9.line_upper,
    ``SharpV9.drift_upper_row,
    ``SharpV9.copied_linear,
    ``SharpV9.pointwise_drift,
    ``SharpV9.drift_on_mask,
    ``SharpV9.scaled_drift,
    ``SharpV9.drift_estimate,
    ``SharpV9.density_strict,
    ``SharpV9.full_continuous,
    ``SharpV9.fullAt_continuous,
    ``SharpV9.averaged_second,
    ``SharpV9.coupled_bounds,
    ``SharpV9.flow_actual,
    ``SharpV9.selector_continuous,
    ``SharpV9.maskJoint,
    ``SharpV9.regError_continuous,
    ``SharpV9.drift_continuous,
    ``SharpV9.residual_continuous,
    ``SharpV9.signed_flow,
    ``SharpV9.dynamics_of_estimates,
    ``SharpV9.estimates_to_H1,
    ``SharpV9.unrestricted_of_estimates,
    ``SharpV9.trace_diag_expand,
    ``SharpV9.lossTerm_nonneg,
    ``SharpV9.trace_loss,
    ``SharpV9.regError_eq,
    ``SharpV9.regError_nonneg,
    ``SharpV9.factor_mul,
    ``SharpV9.scoreNoise_cont,
    ``SharpV9.noise_pull,
    ``SharpV9.update_line,
    ``SharpV9.scoreNoise_update,
    ``SharpV9.gaussWeight_integral,
    ``SharpV9.gaussWeight_stein,
    ``SharpV9.gaussian_tilt,
    ``SharpV9.scoreNoise_add,
    ``SharpV9.gaussWeight_exp,
    ``SharpV9.split_square,
    ``SharpV9.moment_from_linear,
    ``SharpV9.tilted_moment,
    ``SharpV9.loss_of_moment,
    ``SharpV9.lateConstant_pos,
    ``SharpV9.late_scale,
    ``SharpV9.late_face,
    ``SharpV9.late_mask,
    ``SharpV9.late_error,
    ``SharpV9.late_integral,
    ``SharpV9.peak_term,
    ``SharpV9.weight_decay,
    ``SharpV9.peak_decay,
    ``SharpV9.face_count,
    ``SharpV9.peak_rate,
    ``SharpV9.broad_weight,
    ``SharpV9.min_product,
    ``SharpV9.peak_min,
    ``SharpV9.early_min,
    ``SharpV9.factor_column,
    ``SharpV9.loss_of_row,
    ``SharpV9.early_face,
    ``SharpV9.timeScale_pos,
    ``SharpV9.broadScale_pos,
    ``SharpV9.early_total,
    ``SharpV9.early_mask,
    ``SharpV9.maskRate_continuous,
    ``SharpV9.averaged_rate,
    ``SharpV9.early_error,
    ``SharpV9.earlyConstant_pos,
    ``SharpV9.regConstant_pos,
    ``SharpV9.early_integral,
    ``SharpV9.regularization_integral,
    ``SharpV9.residual_of_drift,
    ``SharpV9.estimates_of_drift,
    ``SharpV9.local_drift_to_H1,
    ``SharpV9.unrestricted_of_local_drift,
    ``SharpV9.pairD_formula,
    ``SharpV9.pairD_nonneg,
    ``SharpV9.pairD_total,
    ``SharpV9.corr_symm,
    ``SharpV9.corr_bounds,
    ``SharpV9.drift_identity,
    ``SharpV9.pairDrift_bound,
    ``SharpV9.weight_moment_integrable,
    ``SharpV9.covariance_direction,
    ``SharpV9.cov_integral,
    ``SharpV9.cov_bound,
    ``SharpV9.covMajorant_integrable,
    ``SharpV9.covMajorant_mean,
    ``SharpV9.cov_window_bound,
    ``SharpV9.entry_integrable,
    ``SharpV9.covDrift_integrable,
    ``SharpV9.smoothRidge_integrable,
    ``SharpV9.fixed_drift_bound,
    ``SharpV9.driftDot_cont,
    ``SharpV9.driftScalar_continuous,
    ``SharpV9.driftScalar_bound,
    ``SharpV9.driftShift_measurable,
    ``SharpV9.driftShift_bound,
    ``SharpV9.raw_linear,
    ``SharpV9.linear_section,
    ``SharpV9.drift_row_scale,
    ``SharpV9.diagonal_measurable,
    ``SharpV9.raw_drift,
    ``SharpV9.group_norm_integrable,
    ``SharpV9.driftShift_add,
    ``SharpV9.split_linear,
    ``SharpV9.group_drift_identity,
    ``SharpV9.sliced_measurable,
    ``SharpV9.drift_displaced,
    ``SharpV9.group_inner_bound,
    ``SharpV9.small_exp,
    ``SharpV9.sum_exp,
    ``SharpV9.drift_integral,
    ``SharpV9.facePair_cont,
    ``SharpV9.facePair_sq,
    ``SharpV9.thinned_signed,
    ``SharpV9.group_pair_variance,
    ``SharpV9.facePair_exp,
    ``SharpV9.group_pair_mgf,
    ``SharpV9.exp_cover,
    ``SharpV9.pair_count_exp,
    ``SharpV9.group_envelope,
    ``SharpV9.envelope_norm,
    ``SharpV9.drift_budget,
    ``SharpV9.group_drift_bound,
    ``SharpV9.integrated_drift_of_ridge,
    ``SharpV9.tube_measurable,
    ``SharpV9.tube_integrable,
    ``SharpV9.window_average,
    ``SharpV9.center_measurable,
    ``SharpV9.edge_in_window,
    ``SharpV9.edge_sq,
    ``SharpV9.edge_inner,
    ``SharpV9.gamma_edge_bound,
    ``SharpV9.edge_mean_bound,
    ``SharpV9.factor_unit,
    ``SharpV9.score_coordinate,
    ``SharpV9.null_reindex,
    ``SharpV9.soft_reindex,
    ``SharpV9.soft_nonneg,
    ``SharpV9.pair_pull,
    ``SharpV9.pair_angle_le,
    ``SharpV9.angle_mass,
    ``SharpV9.smooth_angle_le,
    ``SharpV9.ridgeConstant_pos,
    ``SharpV9.smooth_ridge_estimate,
    ``SharpV9.integrated_drift,
    ``SharpV9.local_drift_of_spatial,
    ``SharpV9.H1_of_spatial,
    ``SharpV9.unrestricted_of_spatial,
    ``SharpV9.absShift_measurable,
    ``SharpV9.absShift_bound,
    ``SharpV9.absShift_subadd,
    ``SharpV9.split_subadd,
    ``SharpV9.group_absolute_split,
    ``SharpV9.pair_maximum,
    ``SharpV9.oneFace_cont,
    ``SharpV9.oneFace_bounds,
    ``SharpV9.doubleFace_nn,
    ``SharpV9.scalar_pdf_int,
    ``SharpV9.pdf_double,
    ``SharpV9.scalar_translate,
    ``SharpV9.projected_law,
    ``SharpV9.unit_action,
    ``SharpV9.translate_face,
    ``SharpV9.full_quad,
    ``SharpV9.response_component,
    ``SharpV9.response_square,
    ``SharpV9.quad_sum_le,
    ``SharpV9.energy_pos,
    ``SharpV9.response_energy,
    ``SharpV9.abs_displaced,
    ``SharpV9.abs_inner_bound,
    ``SharpV9.group_absolute_bound,
    ``SharpV9.linear_tilt,
    ``SharpV9.exp_projected_face,
    ``SharpV9.moment_tangent,
    ``SharpV9.projected_stein,
    ``SharpV9.tilted_fourth,
    ``SharpV9.reciprocal_change,
    ``SharpV9.reciprocal_pair,
    ``SharpV9.density_relative,
    ``SharpV9.resolvent_difference,
    ``SharpV9.oneFace_shape,
    ``SharpV9.oneFace_exp,
    ``SharpV9.product_logistic,
    ``SharpV9.product_normal,
    ``SharpV9.doubleFace_decay,
    ``SharpV9.absolute_continuous,
    ``SharpV9.absolute_integral,
    ``SharpV9.integrated_absolute_drift,
    ``SharpV9.inverse_error,
    ``SharpV9.response_compare,
    ``SharpV9.oneFace_average,
    ``SharpV9.coordinate_window,
    ``SharpV9.normal_four_window,
    ``SharpV9.norming_direction,
    ``SharpV9.small_score,
    ``SharpV9.scale_fourth,
    ``SharpV9.face_score_fourth,
    ``SharpV9.curvature_quad,
    ``SharpV9.polar_bound,
    ``SharpV9.base_change,
    ``SharpV9.broad_pdf,
    ``SharpV9.sqrt_double_bound,
    ``SharpV9.coordinate_rate,
    ``SharpV9.residual_fourth,
    ``SharpV9.projection_pdf_fourth,
    ``SharpV9.weighted_axis_fourth,
    ``SharpV9.quadWeight_pos,
    ``SharpV9.quadWeight_cont,
    ``SharpV9.inverse_window,
    ``SharpV9.orthogonal_remainder,
    ``SharpV9.conditional_fourth,
    ``SharpV9.q_abs,
    ``SharpV9.q_response,
    ``SharpV9.solution_distance,
    ``SharpV9.loss_fourth,
    ``SharpV9.fourthFactor_pos,
    ``SharpV9.unified_face_loss,
    ``SharpV9.oneFace_shift_avg,
    ``SharpV9.double_cont,
    ``SharpV9.double_bounded,
    ``SharpV9.quadratic_mass,
    ``SharpV9.local_of_curvature,
    ``SharpV9.spatial_of_curvature,
    ``SharpV9.H1_of_curvature,
    ``SharpV9.unrestricted_of_curvature,
    ``SharpV9.jensen_projection,
    ``SharpV9.projected_score_bound,
    ``SharpV9.scale_conditional,
    ``SharpV9.score_fourth_conditional,
    ``SharpV9.marginalSum_cont,
    ``SharpV9.marginalSum_bounds,
    ``SharpV9.maskMarginal_continuous,
    ``SharpV9.averaged_marginal,
    ``SharpV9.unified_error,
    ``SharpV9.sqrt_cauchy,
    ``SharpV9.root_mass_window,
    ``SharpV9.coordinate_root,
    ``SharpV9.root_rate_cont,
    ``SharpV9.root_rate_bound,
    ``SharpV9.root_rate_average,
    ``SharpV9.conditional_face_loss,
    ``SharpV9.rootSum_cont,
    ``SharpV9.rootSum_bounds,
    ``SharpV9.maskRoot_continuous,
    ``SharpV9.averaged_root,
    ``SharpV9.cs_error,
    ``SharpV9.mean_deriv,
    ``SharpV9.action_deriv,
    ``SharpV9.weightSecond_cont,
    ``SharpV9.weightSecond_bound,
    ``SharpV9.faceSecond_symm,
    ``SharpV9.hessian_line,
    ``SharpV9.hessian_curve,
    ``SharpV9.third_line,
    ``SharpV9.third_swap,
    ``SharpV9.unifiedConstant_pos,
    ``SharpV9.fourth_integral,
    ``SharpV9.fourth_scale,
    ``SharpV9.unified_regularization,
    ``SharpV9.dot_face,
    ``SharpV9.density_action,
    ``SharpV9.density_symm,
    ``SharpV9.density_quad,
    ``SharpV9.density_matrix_cont,
    ``SharpV9.gradient_one,
    ``SharpV9.gradient_curve,
    ``SharpV9.Kformula,
    ``SharpV9.third_from_log_concavity,
    ``SharpV9.share_variance,
    ``SharpV9.face_cost,
    ``SharpV9.raw_energy_le,
    ``SharpV9.weight_moment,
    ``SharpV9.raw_energy_sum,
    ``SharpV9.second_integrable,
    ``SharpV9.raw_energy_integral,
    ``SharpV9.K_upper,
    ``SharpV9.second_linear,
    ``SharpV9.mixed_bound,
    ``SharpV9.curvature_sup,
    ``SharpV9.close_density,
    ``SharpV9.score_deriv,
    ``SharpV9.score_change,
    ``SharpV9.fisher_scalar,
    ``SharpV9.full_scores,
    ``SharpV9.fisher_change,
    ``SharpV9.forms_stable,
    ``SharpV9.mixed_face_sum,
    ``SharpV9.third_of_mixed_sum,
    ``SharpV9.curvature_data,
    ``SharpV9.center_formula,
    ``SharpV9.shareCov_nonneg,
    ``SharpV9.variance_translate,
    ``SharpV9.penalty_pos,
    ``SharpV9.tilt_nonneg,
    ``SharpV9.tilt_translate,
    ``SharpV9.weighted_translation,
    ``SharpV9.curvature_of_variational,
    ``SharpV9.H1_of_variational,
    ``SharpV9.unrestricted_of_variational,
    ``SharpV9.core_smooth,
    ``SharpV9.tilt_continuous,
    ``SharpV9.tilt_integrable,
    ``SharpV9.H1_of_tilt_identity,
    ``SharpV9.unrestricted_of_tilt_identity,
    ``SharpV9.unitLine_zero,
    ``SharpV9.pd_line,
    ``SharpV9.pd_smooth,
    ``SharpV9.pd_comm,
    ``SharpV9.compact_pd,
    ``SharpV9.compact_mul,
    ``SharpV9.mul_compact,
    ``SharpV9.compact_add,
    ``SharpV9.compact_sum,
    ``SharpV9.compact_int,
    ``SharpV9.compact_bound,
    ``SharpV9.gaussian_flux,
    ``SharpV9.gen_compact,
    ``SharpV9.generator_compact,
    ``SharpV9.generator_ibp,
    ``SharpV9.genGrad_cont,
    ``SharpV9.generator_commute,
    ``SharpV9.bochner_identity,
    ``SharpV9.model_line,
    ``SharpV9.model_S_cont,
    ``SharpV9.model_D_cont,
    ``SharpV9.model_drift,
    ``SharpV9.model_score_deriv,
    ``SharpV9.model_V_cont,
    ``SharpV9.model_b_deriv,
    ``SharpV9.model_symm,
    ``SharpV9.model_center,
    ``SharpV9.model_expand,
    ``SharpV9.model_add,
    ``SharpV9.model_quad,
    ``SharpV9.model_energy,
    ``SharpV9.model_cross,
    ``SharpV9.model_offset,
    ``SharpV9.model_boch,
    ``SharpV9.model_square,
    ``SharpV9.tilt_square,
    ``SharpV9.curvature_lower_bound,
    ``SharpV9.tilt_identity_of_score_approx,
    ``SharpV9.H1_of_score_approx,
    ``SharpV9.unrestricted_of_score_approx,
    ``SharpV9.model_integral,
    ``SharpV9.generator_mean,
    ``SharpV9.score_mean,
    ``SharpV9.generator_mem,
    ``SharpV9.score_mem,
    ``SharpV9.pd_plus,
    ``SharpV9.pd_scale,
    ``SharpV9.gen_plus,
    ``SharpV9.gen_scale,
    ``SharpV9.L_ae,
    ``SharpV9.L_inner,
    ``SharpV9.one_ae,
    ``SharpV9.L_center,
    ``SharpV9.tilted_closure,
    ``SharpV9.score_ae,
    ``SharpV9.inner_scalar,
    ``SharpV9.score_center,
    ``SharpV9.error_norm,
    ``SharpV9.score_approx_of_liouville,
    ``SharpV9.H1_of_tilt_liouville,
    ``SharpV9.unrestricted_of_tilt_liouville,
    ``SharpV9.reflect_pd,
    ``SharpV9.clm_coordinates,
    ``SharpV9.flat_convolution,
    ``SharpV9.flat_constant,
    ``SharpV9.model_w_pos,
    ``SharpV9.model_w_cont,
    ``SharpV9.model_ac,
    ``SharpV9.model_volume,
    ``SharpV9.model_integrable_iff,
    ``SharpV9.model_local,
    ``SharpV9.stationary_iff,
    ``SharpV9.liouville_of_weak_flat,
    ``SharpV9.H1_of_weak_flat,
    ``SharpV9.unrestricted_of_weak_flat,
    ``SharpV9.moll_smooth,
    ``SharpV9.moll_int,
    ``SharpV9.moll_pd,
    ``SharpV9.reflect_second,
    ``SharpV9.local_mul_cont,
    ``SharpV9.mass_local,
    ``SharpV9.current_local,
    ``SharpV9.stationary_pde,
    ``SharpV9.normal_line,
    ``SharpV9.model_w_smooth,
    ``SharpV9.model_w_deriv,
    ``SharpV9.reg_smooth,
    ``SharpV9.reg_flux,
    ``SharpV9.compact_vol,
    ``SharpV9.volume_ibp,
    ``SharpV9.flux_smooth,
    ``SharpV9.flux_div,
    ``SharpV9.stationary_flux,
    ``SharpV9.energy_pd,
    ``SharpV9.cutoff_scalar,
    ``SharpV9.compact_square,
    ``SharpV9.grad_integrable,
    ``SharpV9.edge_integrable,
    ``SharpV9.err_integrable,
    ``SharpV9.err_cont,
    ``SharpV9.cutoff_energy,
    ``SharpV9.shrink_pos,
    ``SharpV9.bigCut_pd,
    ``SharpV9.cut_covers,
    ``SharpV9.cut_grad_bound,
    ``SharpV9.cut_edge_limit,
    ``SharpV9.dual_integrable,
    ``SharpV9.dual_bound,
    ``SharpV9.weak_flat_of_limit,
    ``SharpV9.weak_flat_of_smoothing,
    ``SharpV9.H1_of_smoothing,
    ``SharpV9.unrestricted_of_smoothing,
    ``SharpV9.moving_bound,
    ``SharpV9.avg_ae,
    ``SharpV9.kernel_int,
    ``SharpV9.avg_int,
    ``SharpV9.avg_total,
    ``SharpV9.avg_nonneg,
    ``SharpV9.avg_control,
    ``SharpV9.control_mul,
    ``SharpV9.control_sub,
    ``SharpV9.compact_control,
    ``SharpV9.square_limit,
    ``SharpV9.linear_limit,
    ``SharpV9.major_int,
    ``SharpV9.major_nonneg,
    ``SharpV9.mass_control,
    ``SharpV9.reg_control,
    ``SharpV9.err_control,
    ``SharpV9.reg_ae,
    ``SharpV9.err_ae,
    ``SharpV9.edge_limit,
    ``SharpV9.commutator_limit,
    ``SharpV9.smooth_limit,
    ``SharpV9.raw_first_moment,
    ``SharpV9.mean_le_absolute,
    ``SharpV9.revision_estimates,
    ``SharpV9.revision_H1,
    ``SharpV9.weak_constancy,
    ``SharpV9.generator_density,
    ``SharpV9.tilt_liouville,
    ``SharpV9.tilt_identity,
    ``SharpV9.appendix_H1,
    ``SharpV9.theorem_one,
    ``SharpV9.theorem_two,
    ``SharpV9.sharp_bounded,
    ``SharpV9.corollary_one,
    ``SharpV9.corollary_two,
    ``SharpV9.corollary_three_bounded,
    ``SharpV9.corollary_three_orlicz,
    ``SharpV9.corollary_three_polynomial,
    ``SharpV9.outer_supremum,
    ``SharpV9.theorem_one_factor_exists,
    ``SharpV9.cap_pair_minimum]
  let env ← getEnv
  let (_, axiomState) := ((targets.forM Lean.CollectAxioms.collect).run env).run {}
  for axiomName in axiomState.axioms do
    unless allowed.contains axiomName do
      throwError "Unexpected axiom {axiomName}"
  logInfo m!"{targets.size} V11 theorems checked. Transitive axioms: {axiomState.axioms.toList}"

#print SharpV9.DerivativeBounds
#print SharpV9.Poly.EnvelopeBound
#print SharpV9.Poly.CombinedBound
#print SharpV9.Poly.FacesEnvelope
#print SharpV9.Poly.FacesCombined
#print RectangleCLTArxivV1.PolynomialFourthBound
#print RectangleCLTArxivV1.polynomialFourthWidthRate
#print RectangleCLTArxivV1.PolyhedralAllFacesFourthBound
#print RectangleCLTArxivV1.intrinsicBoundaryCoefficient
#print SharpV9.TiltSmoothLimit
#print SharpV9.SmoothLimit
#print SharpV9.WeakFlatTarget
#print SharpV9.Stationary
#print SharpV9.WeakFlat
#print SharpV9.TiltLiouville
#print SharpV9.WeakConstancy
#print SharpV9.TiltModel.μ
#print SharpV9.TiltModel.b
#print SharpV9.generator
#print SharpV9.ScoreApprox
#print SharpV9.TiltModel.square
#print SharpV9.TiltIdentity
#print SharpV9.VariationalTarget
#print SharpV9.TestCore
#print SharpV9.tiltIntegrand
#print SharpV9.coreGrad
#print SharpV9.corePenalty
#print SharpV9.FaceControl
#print SharpV9.weightedCurvature
#print SharpV9.CurvatureTarget
#print SharpV9.CurvatureData
#print SharpV9.SpatialTarget
#print SharpV9.SmoothRidgeEstimate
#print SharpV9.LocalDriftTarget
#print SharpV9.LocalAndDrift
#print SharpV9.EstimatesTarget
#print SharpV9.LocalAndIntegral
#print SharpV9.LocalBounds
#print SharpV9.RowStable
#print SharpV9.DriftUpper
#print SharpV9.residual
#print SharpV9.regError
#print SharpV9.DynamicsTarget
#print SharpV9.Dynamics
#print SharpV9.Flow
#print SharpV9.ShiftedTarget
#print SharpV9.WindowBound
#print SharpV9.H1Target
#print SharpV9.UnrestrictedCLT
#print SharpV9.EntropyIncrement
#print SharpV9.OuterIncrements
#print SharpV9.SharpBound
#print SharpV9.Poly.widthRate
#print SharpV9.subexpRate
#print SharpV9.quadWeight
#print SharpV9.rootRate
#print SharpV9.pairScale
#print SharpV9.normalizedPairMax
#print SharpV9.absShift
#print SharpV9.absoluteDrift
#print SharpV9.oneFace
#print SharpV9.doubleFace
#print SharpV9.fourthFactor
#print SharpV9.unifiedConstant
#check SharpV9.residual_fourth
#print axioms SharpV9.residual_fourth
#check SharpV9.projection_pdf_fourth
#print axioms SharpV9.projection_pdf_fourth
#check SharpV9.weighted_axis_fourth
#print axioms SharpV9.weighted_axis_fourth
#check SharpV9.orthogonal_remainder
#print axioms SharpV9.orthogonal_remainder
#check SharpV9.conditional_fourth
#print axioms SharpV9.conditional_fourth
#check SharpV9.jensen_projection
#print axioms SharpV9.jensen_projection
#check SharpV9.projected_score_bound
#print axioms SharpV9.projected_score_bound
#check SharpV9.scale_conditional
#print axioms SharpV9.scale_conditional
#check SharpV9.score_fourth_conditional
#print axioms SharpV9.score_fourth_conditional
#check SharpV9.inverse_window
#print axioms SharpV9.inverse_window
#check SharpV9.oneFace_shift_avg
#print axioms SharpV9.oneFace_shift_avg
#check SharpV9.quadratic_mass
#print axioms SharpV9.quadratic_mass
#check SharpV9.sqrt_cauchy
#print axioms SharpV9.sqrt_cauchy
#check SharpV9.root_mass_window
#print axioms SharpV9.root_mass_window
#check SharpV9.coordinate_root
#print axioms SharpV9.coordinate_root
#check SharpV9.root_rate_average
#print axioms SharpV9.root_rate_average
#check SharpV9.conditional_face_loss
#print axioms SharpV9.conditional_face_loss
#check SharpV9.averaged_root
#print axioms SharpV9.averaged_root
#check SharpV9.cs_error
#print axioms SharpV9.cs_error
#check SharpV9.weighted_translation
#print axioms SharpV9.weighted_translation
#check SharpV9.coupled_bounds
#print axioms SharpV9.coupled_bounds
#check SharpV9.pair_maximum
#print axioms SharpV9.pair_maximum
#check SharpV9.abs_inner_bound
#print axioms SharpV9.abs_inner_bound
#check SharpV9.group_absolute_bound
#print axioms SharpV9.group_absolute_bound
#check SharpV9.integrated_absolute_drift
#print axioms SharpV9.integrated_absolute_drift
#check SharpV9.mean_le_absolute
#print axioms SharpV9.mean_le_absolute
#check SharpV9.face_score_fourth
#print axioms SharpV9.face_score_fourth
#check SharpV9.tilted_fourth
#print axioms SharpV9.tilted_fourth
#check SharpV9.coordinate_window
#print axioms SharpV9.coordinate_window
#check SharpV9.sqrt_double_bound
#print axioms SharpV9.sqrt_double_bound
#check SharpV9.unified_error
#print axioms SharpV9.unified_error
#check SharpV9.fourth_integral
#print axioms SharpV9.fourth_integral
#check SharpV9.unified_regularization
#print axioms SharpV9.unified_regularization
#check SharpV9.revision_estimates
#print axioms SharpV9.revision_estimates
#check SharpV9.revision_H1
#print axioms SharpV9.revision_H1
#check SharpV9.unrestricted_of_H1
#check SharpV9.polynomial_of_H1
#check SharpV9.theorem_one_of_H1
#check SharpV9.dimension_of_H1
#check SharpV9.corollary_one_of_H1
#check SharpV9.corollary_two_of_H1
#check SharpV9.Poly.theorem_two_of_H1
#check SharpV9.Poly.bounded_faces
#check SharpV9.Poly.orlicz_faces
#check SharpV9.Poly.polynomial_faces
#check SharpV9.proposition_one
#check SharpV9.weighted_ridge
#check SharpV9.curvature_glb
#check SharpV9.sharp_of_paths
#check SharpV9.variance_partition
#check SharpV9.signed_heat
#check SharpV9.taylor_error
#check SharpV9.seed_disintegration
#check SharpV9.shifted_to_H1
#check SharpV9.actual_partition
#check SharpV9.group_pair_law
#check SharpV9.fixed_group_shell
#check SharpV9.group_window
#check SharpV9.perturb_lipschitz
#check SharpV9.faceDensity_gaussian
#check SharpV9.interval_density
#check SharpV9.ent_formula
#check SharpV9.shifted_as_test
#check SharpV9.endpoint_actual
#check SharpV9.dynamics_to_H1
#check SharpV9.valuePath_continuous
#check SharpV9.test_deriv
#check SharpV9.density_deriv
#check SharpV9.response_norm
#check SharpV9.face_damping
#check SharpV9.solve_deriv
#check SharpV9.solutionTest_deriv
#check SharpV9.solutionGradient_deriv
#check SharpV9.heat_time
#check SharpV9.moving_solution
#check SharpV9.pathKernel_deriv
#check SharpV9.path_damping
#check SharpV9.energy_nonneg
#check SharpV9.path_first
#check SharpV9.path_second
#check SharpV9.valuePath_deriv
#check SharpV9.centered_deriv
#check SharpV9.row_error
#check SharpV9.remainder_copy
#check SharpV9.common_trace
#check SharpV9.copy_trace_bound
#check SharpV9.mask_distance
#check SharpV9.pointwise_first
#check SharpV9.averaged_first
#check SharpV9.averaged_energy_nonneg
#check SharpV9.remainder_integral
#check SharpV9.drift_copy
#check SharpV9.totalGradient_deriv
#check SharpV9.drift_upper_row
#check SharpV9.drift_estimate
#check SharpV9.averaged_second
#check SharpV9.flow_actual
#check SharpV9.residual_continuous
#check SharpV9.signed_flow
#check SharpV9.dynamics_of_estimates
#check SharpV9.estimates_to_H1
#check SharpV9.unrestricted_of_estimates
#check SharpV9.trace_loss
#check SharpV9.regError_eq
#check SharpV9.regError_nonneg
#check SharpV9.gaussWeight_stein
#check SharpV9.gaussian_tilt
#check SharpV9.tilted_moment
#check SharpV9.late_error
#check SharpV9.late_integral
#check SharpV9.peak_rate
#check SharpV9.early_min
#check SharpV9.early_error
#check SharpV9.early_integral
#check SharpV9.regularization_integral
#check SharpV9.local_drift_to_H1
#check SharpV9.unrestricted_of_local_drift
#check SharpV9.pairD_formula
#check SharpV9.drift_identity
#check SharpV9.pairDrift_bound
#check SharpV9.covariance_direction
#check SharpV9.cov_window_bound
#check SharpV9.fixed_drift_bound
#check SharpV9.raw_drift
#check SharpV9.group_drift_identity
#check SharpV9.drift_displaced
#check SharpV9.group_inner_bound
#check SharpV9.drift_integral
#check SharpV9.group_pair_variance
#check SharpV9.group_pair_mgf
#check SharpV9.group_envelope
#check SharpV9.integrated_drift_of_ridge
#check SharpV9.window_average
#check SharpV9.edge_inner
#check SharpV9.gamma_edge_bound
#check SharpV9.edge_mean_bound
#check SharpV9.smooth_angle_le
#check SharpV9.smooth_ridge_estimate
#check SharpV9.integrated_drift
#check SharpV9.local_drift_of_spatial
#check SharpV9.H1_of_spatial
#check SharpV9.unrestricted_of_spatial
#check SharpV9.response_energy
#check SharpV9.resolvent_difference
#check SharpV9.response_compare
#check SharpV9.base_change
#check SharpV9.q_response
#check SharpV9.local_of_curvature
#check SharpV9.spatial_of_curvature
#check SharpV9.H1_of_curvature
#check SharpV9.unrestricted_of_curvature
#check SharpV9.hessian_curve
#check SharpV9.third_swap
#check SharpV9.gradient_curve
#check SharpV9.Kformula
#check SharpV9.third_from_log_concavity
#check SharpV9.K_upper
#check SharpV9.mixed_bound
#check SharpV9.curvature_sup
#check SharpV9.score_change
#check SharpV9.forms_stable
#check SharpV9.curvature_data
#check SharpV9.variance_translate
#check SharpV9.tilt_translate
#check SharpV9.curvature_of_variational
#check SharpV9.H1_of_variational
#check SharpV9.unrestricted_of_variational
#check SharpV9.tilt_integrable
#check SharpV9.H1_of_tilt_identity
#check SharpV9.unrestricted_of_tilt_identity
#check SharpV9.generator_ibp
#check SharpV9.bochner_identity
#check SharpV9.model_drift
#check SharpV9.model_b_deriv
#check SharpV9.model_energy
#check SharpV9.model_cross
#check SharpV9.model_offset
#check SharpV9.tilt_square
#check SharpV9.curvature_lower_bound
#check SharpV9.tilt_identity_of_score_approx
#check SharpV9.H1_of_score_approx
#check SharpV9.unrestricted_of_score_approx
#check SharpV9.generator_mean
#check SharpV9.score_mean
#check SharpV9.L_inner
#check SharpV9.tilted_closure
#check SharpV9.error_norm
#check SharpV9.score_approx_of_liouville
#check SharpV9.H1_of_tilt_liouville
#check SharpV9.unrestricted_of_tilt_liouville
#check SharpV9.flat_constant
#check SharpV9.model_volume
#check SharpV9.model_local
#check SharpV9.stationary_iff
#check SharpV9.liouville_of_weak_flat
#check SharpV9.H1_of_weak_flat
#check SharpV9.unrestricted_of_weak_flat
#check SharpV9.stationary_pde
#check SharpV9.model_w_deriv
#check SharpV9.reg_flux
#check SharpV9.stationary_flux
#check SharpV9.cutoff_energy
#check SharpV9.cut_covers
#check SharpV9.cut_grad_bound
#check SharpV9.cut_edge_limit
#check SharpV9.dual_bound
#check SharpV9.weak_flat_of_limit
#check SharpV9.weak_flat_of_smoothing
#check SharpV9.H1_of_smoothing
#check SharpV9.unrestricted_of_smoothing
#check SharpV9.moving_bound
#check SharpV9.avg_ae
#check SharpV9.avg_control
#check SharpV9.square_limit
#check SharpV9.linear_limit
#check SharpV9.reg_ae
#check SharpV9.err_ae
#check SharpV9.edge_limit
#check SharpV9.commutator_limit
#check SharpV9.smooth_limit
#check SharpV9.weak_constancy
#check SharpV9.generator_density
#check SharpV9.tilt_liouville
#check SharpV9.tilt_identity
#check SharpV9.appendix_H1
#check SharpV9.theorem_one
#check SharpV9.theorem_two
#check SharpV9.sharp_bounded
#check SharpV9.corollary_one
#check SharpV9.corollary_two
#check SharpV9.corollary_three_bounded
#check SharpV9.corollary_three_orlicz
#check SharpV9.corollary_three_polynomial
#check SharpV9.outer_supremum
#check SharpV9.theorem_one_factor_exists
#check SharpV9.cap_pair_minimum
#check SharpV9.unrestricted_of_dynamics
#check SharpV9.interpolation_is_split
#check SharpV9.test_as_convolution
#check SharpV9.balanced_signs
#check SharpV9.group_shell
#check SharpV9.raw_shell
#check SharpV9.shift_cost
#check SharpV9.unshift
#check SharpV9.center_formula
#check SharpV9.curvature_transfer
#check SharpV9.mixed_face_sum
#check SharpV9.third_of_mixed_sum
#check SharpV9.close_density
#check SharpV9.regularize_interval
#check SharpV9.slope_bound
#check SharpV9.contraction
#check SharpV9.solve_eq
#check SharpV9.solve_lipschitz
#check SharpV9.envelope_identity
#check SharpV9.heat_defect
#check SharpV9.row_energy
#check SharpV9.inverse_compare
#check SharpV9.trace_compare
#check SharpV9.trace_damping
#check SharpV9.inverse_error
#check SharpV9.solution_distance
#check SharpV9.scaled_drift
#check SharpV9.selector_deriv
#check SharpV9.rowDelta_copy
#check SharpV9.line_error
#check SharpV9.calibrated_error
#check SharpV9.common_speed
#check SharpV9.window_rate
#check SharpV9.pertTest_eq
#check SharpV9.correction_bound
#check SharpV9.correction_expectation
#check SharpV9.move_test
#check SharpV9.solve_endpoint
#check SharpV9.small_score
#check SharpV9.norming_direction
#check SharpV9.projected_stein
#check SharpV9.oneFace_average
#check SharpV9.doubleFace_decay
#check SharpV9.fourth_scale
#check SharpV9.pair_pull
#check SharpV9.pair_angle_le
#check SharpV9.soft_reindex
#check SharpV9.group_absolute_split
#check SharpV9.absolute_integral
#check SharpV9.Flow.bound
#check SharpV9.shifted_of_dynamics
#check RectangleCLTArxivV1.averaged_translated_derivative_intrinsic
#check RectangleCLTArxivV1.bounded_sum_expected_maximum_factor_exists
#check RectangleCLTArxivV1.cap_one_projection_small_interval_nonneg
#check RectangleCLTArxivV1.cap_seededFourthRemainder_rank_abs_intervalIntegrable
#check RectangleCLTArxivV1.cap_seededFourthRemainder_rank_complementary_bound
#check RectangleCLTArxivV1.cap_seededFourthRemainder_rank_intervalIntegrable
#check RectangleCLTArxivV1.cap_two_projection_small_box_nonneg
#check RectangleCLTArxivV1.corollary_1_normalized_observations
#check RectangleCLTArxivV1.corollary_2_intrinsic
#check RectangleCLTArxivV1.corollary_3_intrinsic
#check RectangleCLTArxivV1.exists_lowerDense_upper_constant
#check RectangleCLTArxivV1.gaussian_mean_relative_to_single_face
#check RectangleCLTArxivV1.integral_logisticEnvelope_intrinsic
#check RectangleCLTArxivV1.intrinsicFourthMomentCLT_factor_exists
#check RectangleCLTArxivV1.lemma_1_bounded_model
#check RectangleCLTArxivV1.lemma_2_smoothing_error
#check RectangleCLTArxivV1.lemma_B1_gaussian_seed_interpolation
#check RectangleCLTArxivV1.lemma_B2_intrinsic_paired_restoration
#check RectangleCLTArxivV1.lemma_B5_intrinsic_threshold
#check RectangleCLTArxivV1.lemma_C1_gaussian_model
#check RectangleCLTArxivV1.lemma_C1_rademacher_boundary
#check RectangleCLTArxivV1.lemma_C1_rademacher_maximum
#check RectangleCLTArxivV1.lemma_C2_expected_maximum
#check RectangleCLTArxivV1.lemma_E1_expected_maximum
#check RectangleCLTArxivV1.lemma_E2_intrinsic_comparison
#check RectangleCLTArxivV1.lemma_E3_intrinsic_smoothing
#check RectangleCLTArxivV1.lemma_E4_paired_slepian
#check RectangleCLTArxivV1.lemma_E5_truncated_bennett_maximum
#check RectangleCLTArxivV1.lemma_E5_truncated_bennett_maximum_zero_variance
#check RectangleCLTArxivV1.lemma_F_1_uniform_scalar_moderate_tail
#check RectangleCLTArxivV1.lemma_F_2_independently_shifted_variables
#check RectangleCLTArxivV1.lemma_F_3_common_symmetric_construction
#check RectangleCLTArxivV1.logistic_matrix_estimate_intrinsic
#check RectangleCLTArxivV1.proposition_1_intrinsic_derivatives
#check RectangleCLTArxivV1.selector_nuclear_bound_intrinsic_paper
#check RectangleCLTArxivV1.theorem4_bounded_symmetric_lower
#check RectangleCLTArxivV1.theorem_1_intrinsic_clt
#check RectangleCLTArxivV1.theorem_2_i_intrinsic
#check RectangleCLTArxivV1.theorem_2_ii_intrinsic
#check RectangleCLTArxivV1.theorem_2_intrinsic
#check RectangleCLTArxivV1.theorem_2_intrinsic_with_min
#check RectangleCLTArxivV1.theorem_3_intrinsic
#check RectangleCLTArxivV1.theorem_3_intrinsic_positive_dimensions
#check RectangleCLTArxivV1.theorem_5_fourth_moment_lower
#check RectangleCLTArxivV1.theorem_5_fourth_moment_two_sided
#check RectangleCLTArxivV1.theorem_6_growing_fourth_moment_lower
#check RectangleCLTArxivV1.theorem_7_fixed_envelope_fourth_lower
#check RectangleCLTArxivV1.theorem_7_polynomial_envelope_lower
#check RectangleCLTArxivV1.theorem_8_sparse_polynomial_moment_lower
#check RectangleCLTArxivV1.theorem_8_sparse_polynomial_moment_two_sided
#check RectangleCLTArxivV1.polyhedralIntrinsicWidth_le
#print axioms RectangleCLTArxivV1.polyhedralIntrinsicWidth_le
#check RectangleCLTArxivV1.cap_seeded_single_sum_bound
#print axioms RectangleCLTArxivV1.cap_seeded_single_sum_bound
#check RectangleCLTArxivV1.cap_seeded_pair_parallel_zero
#print axioms RectangleCLTArxivV1.cap_seeded_pair_parallel_zero
#print axioms SharpV9.outer_supremum
#print axioms SharpV9.theorem_one_factor_exists
#print axioms SharpV9.cap_pair_minimum
#print axioms SharpV9.smooth_limit
#print axioms SharpV9.tilt_identity
#print axioms SharpV9.appendix_H1
#print axioms SharpV9.theorem_one
#print axioms SharpV9.theorem_two
#print axioms SharpV9.corollary_one
#print axioms SharpV9.corollary_two
#print axioms SharpV9.corollary_three_bounded
#print axioms SharpV9.corollary_three_orlicz
#print axioms SharpV9.corollary_three_polynomial
