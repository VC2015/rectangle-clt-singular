from pathlib import Path
import re,csv
r=Path(__file__).resolve().parent
seq="Path Calibration Entropy Rate Bridge Main Derivative Standardize Subexp Endpoints Cutoff Kernels Polynomial Combined Projection ProjectionMoments Variational Ridge Resolvent Heat Partition Uniform Seed CommonShift ShiftReduction Group Shell GroupLaw FixedPoint Window Density Logistic Mixture Smoothing Ratio Marginal Regular Actual".split()
seq=[m for m in seq if (r/"SharpV9"/(m+".lean")).exists()]
deps={f.stem:set(re.findall(r"^import SharpV9\.(\w+)",f.read_text(),re.M)) for f in (r/'SharpV9').glob('*.lean')}
while set(deps)-set(seq):
 ready=sorted(m for m in set(deps)-set(seq) if deps[m]<=set(seq))
 assert ready, "missing or cyclic dependencies"
 seq.extend(ready)
assert set(seq)==set(p.stem for p in (r/"SharpV9").glob("*.lean"))
(r/'modules.txt').write_text('\n'.join(seq)+'\n')
a=[]
for m in seq:
 s=(r/"SharpV9"/(m+'.lean')).read_text()
 ns=re.search(r'^namespace (\S+)',s,re.M)[1]
 a.extend(ns+'.'+name for name in re.findall(r'^theorem (\S+)',s,re.M))
pre='\n'.join('import SharpV9.'+m for m in seq)+'''
import RectangleCLTArxivV1
import Lean.Util.CollectAxioms
import Lean.Elab.Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[
    '''+',\n    '.join('``'+x for x in a)+''']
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
'''
for t in ['quadWeight','rootRate','pairScale','normalizedPairMax','absShift','absoluteDrift','oneFace','doubleFace','fourthFactor','unifiedConstant']:
 pre+='#print SharpV9.'+t+'\n'
for t in ['residual_fourth','projection_pdf_fourth','weighted_axis_fourth','orthogonal_remainder','conditional_fourth','jensen_projection','projected_score_bound','scale_conditional','score_fourth_conditional','inverse_window','oneFace_shift_avg','quadratic_mass','sqrt_cauchy','root_mass_window','coordinate_root','root_rate_average','conditional_face_loss','averaged_root','cs_error','weighted_translation','coupled_bounds','pair_maximum','abs_inner_bound','group_absolute_bound','integrated_absolute_drift','mean_le_absolute','face_score_fourth','tilted_fourth','coordinate_window','sqrt_double_bound','unified_error','fourth_integral','unified_regularization','revision_estimates','revision_H1']:
 pre+='#check SharpV9.'+t+'\n#print axioms SharpV9.'+t+'\n'
for t in ['unrestricted_of_H1','polynomial_of_H1','theorem_one_of_H1','dimension_of_H1','corollary_one_of_H1','corollary_two_of_H1','Poly.theorem_two_of_H1','Poly.bounded_faces','Poly.orlicz_faces','Poly.polynomial_faces','proposition_one','weighted_ridge','curvature_glb','sharp_of_paths','variance_partition','signed_heat','taylor_error','seed_disintegration','shifted_to_H1','actual_partition','group_pair_law','fixed_group_shell','group_window','perturb_lipschitz','faceDensity_gaussian','interval_density','ent_formula','shifted_as_test','endpoint_actual','dynamics_to_H1','valuePath_continuous','test_deriv','density_deriv','response_norm','face_damping','solve_deriv','solutionTest_deriv','solutionGradient_deriv','heat_time','moving_solution','pathKernel_deriv','path_damping','energy_nonneg','path_first','path_second','valuePath_deriv','centered_deriv','row_error','remainder_copy','common_trace','copy_trace_bound','mask_distance','pointwise_first','averaged_first','averaged_energy_nonneg','remainder_integral','drift_copy','totalGradient_deriv','drift_upper_row','drift_estimate','averaged_second','flow_actual','residual_continuous','signed_flow','dynamics_of_estimates','estimates_to_H1','unrestricted_of_estimates','trace_loss','regError_eq','regError_nonneg','gaussWeight_stein','gaussian_tilt','tilted_moment','late_error','late_integral','peak_rate','early_min','early_error','early_integral','regularization_integral','local_drift_to_H1','unrestricted_of_local_drift','pairD_formula','drift_identity','pairDrift_bound','covariance_direction','cov_window_bound','fixed_drift_bound','raw_drift','group_drift_identity','drift_displaced','group_inner_bound','drift_integral','group_pair_variance','group_pair_mgf','group_envelope','integrated_drift_of_ridge','window_average','edge_inner','gamma_edge_bound','edge_mean_bound','smooth_angle_le','smooth_ridge_estimate','integrated_drift','local_drift_of_spatial','H1_of_spatial','unrestricted_of_spatial','response_energy','resolvent_difference','response_compare','base_change','q_response','local_of_curvature','spatial_of_curvature','H1_of_curvature','unrestricted_of_curvature','hessian_curve','third_swap','gradient_curve','Kformula','third_from_log_concavity','K_upper','mixed_bound','curvature_sup','score_change','forms_stable','curvature_data','variance_translate','tilt_translate','curvature_of_variational','H1_of_variational','unrestricted_of_variational','tilt_integrable','H1_of_tilt_identity','unrestricted_of_tilt_identity','generator_ibp','bochner_identity','model_drift','model_b_deriv','model_energy','model_cross','model_offset','tilt_square','curvature_lower_bound','tilt_identity_of_score_approx','H1_of_score_approx','unrestricted_of_score_approx','generator_mean','score_mean','L_inner','tilted_closure','error_norm','score_approx_of_liouville','H1_of_tilt_liouville','unrestricted_of_tilt_liouville','flat_constant','model_volume','model_local','stationary_iff','liouville_of_weak_flat','H1_of_weak_flat','unrestricted_of_weak_flat','stationary_pde','model_w_deriv','reg_flux','stationary_flux','cutoff_energy','cut_covers','cut_grad_bound','cut_edge_limit','dual_bound','weak_flat_of_limit','weak_flat_of_smoothing','H1_of_smoothing','unrestricted_of_smoothing','moving_bound','avg_ae','avg_control','square_limit','linear_limit','reg_ae','err_ae','edge_limit','commutator_limit','smooth_limit','weak_constancy','generator_density','tilt_liouville','tilt_identity','appendix_H1','theorem_one','theorem_two','sharp_bounded','corollary_one','corollary_two','corollary_three_bounded','corollary_three_orlicz','corollary_three_polynomial','outer_supremum','theorem_one_factor_exists','cap_pair_minimum','unrestricted_of_dynamics']:
 pre+='#check SharpV9.'+t+'\n'
# Include the type of every declaration referenced by the Appendix H concordance.
for row in list(csv.reader((r/'H-map.csv').open()))[1:]:
 for name in row[6].split(', '):
    entry='#check SharpV9.'+name+'\n'
    if entry not in pre:pre+=entry
# The mapped public types allow direct review alongside the new theorem types.
public=sorted({d for row in list(csv.reader((r/'Statement-map.csv').open()))[1:]
               for d in row[7].split(', ') if d})
for t in public:
 pre+='#check RectangleCLTArxivV1.'+t+'\n'
for t in ['polyhedralIntrinsicWidth_le','cap_seeded_single_sum_bound','cap_seeded_pair_parallel_zero']:
 pre+='#check RectangleCLTArxivV1.'+t+'\n#print axioms RectangleCLTArxivV1.'+t+'\n'
for t in ['outer_supremum','theorem_one_factor_exists','cap_pair_minimum','smooth_limit', 'tilt_identity', 'appendix_H1', 'theorem_one', 'theorem_two', 'corollary_one', 'corollary_two', 'corollary_three_bounded', 'corollary_three_orlicz', 'corollary_three_polynomial']:
 pre+='#print axioms SharpV9.'+t+'\n'
(r/'AuditV11.lean').write_text(pre)
print(len(a))
