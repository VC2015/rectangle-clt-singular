import RectangleCLTArxivV1
import Lean.Util.CollectAxioms
import Lean.Elab.Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[
``RectangleCLTArxivV1.cap_one_projection_small_interval_of_lower_variance,
    ``RectangleCLTArxivV1.cap_two_projection_small_box_of_lower_variance,
    ``RectangleCLTArxivV1.cap_one_face_tuple_mass_of_lower_variance,
    ``RectangleCLTArxivV1.cap_two_face_tuple_mass_of_lower_variance,
    ``RectangleCLTArxivV1.cap_one_face_tuple_mass_product,
    ``RectangleCLTArxivV1.cap_two_face_tuple_mass_product,
    ``RectangleCLTArxivV1.cap_seeded_single_sum_bound,
    ``RectangleCLTArxivV1.cap_seeded_pair_parallel_zero,
    ``RectangleCLTArxivV1.cap_seeded_small_angle_pattern_bound,
    ``RectangleCLTArxivV1.cap_seeded_pair_pattern_bound,
    ``RectangleCLTArxivV1.cap_covariance_minimal_factor,
    ``RectangleCLTArxivV1.polyhedralIntrinsicWidth_le]
  let env ← getEnv
  let (_, axiomState) := ((targets.forM Lean.CollectAxioms.collect).run env).run {}
  for axiomName in axiomState.axioms do
    unless allowed.contains axiomName do
      throwError "Unexpected axiom {axiomName}"
  logInfo m!"{targets.size} additional public declarations checked. Transitive axioms: {axiomState.axioms.toList}"

#check RectangleCLTArxivV1.cap_one_projection_small_interval_of_lower_variance
#check RectangleCLTArxivV1.cap_two_projection_small_box_of_lower_variance
#check RectangleCLTArxivV1.cap_one_face_tuple_mass_of_lower_variance
#check RectangleCLTArxivV1.cap_two_face_tuple_mass_of_lower_variance
#check RectangleCLTArxivV1.cap_one_face_tuple_mass_product
#check RectangleCLTArxivV1.cap_two_face_tuple_mass_product
#check RectangleCLTArxivV1.cap_seeded_single_sum_bound
#check RectangleCLTArxivV1.cap_seeded_pair_parallel_zero
#check RectangleCLTArxivV1.cap_seeded_small_angle_pattern_bound
#check RectangleCLTArxivV1.cap_seeded_pair_pattern_bound
#check RectangleCLTArxivV1.cap_covariance_minimal_factor
#check RectangleCLTArxivV1.polyhedralIntrinsicWidth_le
