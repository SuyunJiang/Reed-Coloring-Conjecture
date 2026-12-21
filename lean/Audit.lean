import Reed.Equivalence
import Reed.PathChecks
import Reed.Probability

/-! The binder types matter here. In particular, a list-coloring witness
in Reed.paper is a proper graph coloring. Print its full type explicitly. -/
set_option pp.funBinderTypes true

-- Read these first. They require only finite, nonempty vertex types.
#check Reed.theorem1_finite
#check Reed.proposition2_finite
#check Reed.corollary_finite

-- Original entry points, followed by the definitions they rely on.
#check Reed.theorem1_real
#check Reed.paper
#check Reed.paper_partial
#check Reed.corollary
#check Reed.ceilCube_eq
#check Reed.half_up
#print Reed.overhead
#check SimpleGraph.Coloring.valid
#check SimpleGraph.chromaticNumber_le_iff_colorable
#print Reed.Admits
#print Reed.Choosable
#print Reed.listChromaticNumber

-- These equivalences apply for every threshold.
#check Reed.chromatic_bound_iff
#check Reed.admit_across_universes
#check Reed.list_bound_iff
#check Reed.partial_iff_induced

-- Check the context of the path lemmas as well as the conclusions.
#check Reed.proposition2
#check Reed.arc_iff_neighborhood
#print Reed.incoming
#check Reed.reach_succ
#check Reed.lemma3
#check Reed.lemma3_path
#check Reed.equation4
#check Reed.lemma4
#check Reed.class_replacement
#check Reed.rainbow_iff_path
#check Reed.lemma5_adj
#check Reed.lemma5
#check Reed.path_unique
#check Reed.path_counts

-- The last estimate on page 5, over all subsets of the union of the lists.
#check Reed.Reserve.split_lists
#check Reed.Reserve.total_weight
#check Reed.Reserve.paper_probability

#print axioms Reed.lemma3
#print axioms Reed.degree_bound
#print axioms Reed.lemma4
#print axioms Reed.collision
#print axioms Reed.lemma5
#print axioms Reed.forward
#print axioms Reed.backward
#print axioms Reed.proposition2
#print axioms Reed.ordinary
#print axioms Reed.Reserve.split_lists
#print axioms Reed.theorem1_lists
#print axioms Reed.theorem1
#print axioms Reed.theorem1_real
#print axioms Reed.corollary
#print axioms Reed.paper_partial
#print axioms Reed.paper
#print axioms Reed.ceilCube_eq
#print axioms Reed.half_up
#print axioms Reed.lemma5_adj
#print axioms Reed.chromatic_bound_iff
#print axioms Reed.admit_across_universes
#print axioms Reed.list_bound_iff
#print axioms Reed.partial_iff_induced
#print axioms Reed.theorem1_finite
#print axioms Reed.proposition2_finite
#print axioms Reed.corollary_finite
#print axioms Reed.arc_iff_neighborhood
#print axioms Reed.Route.as_path
#print axioms Reed.lemma3_path
#print axioms Reed.rainbow_iff_path
#print axioms Reed.singleton_count
#print axioms Reed.equation4
#print axioms Reed.class_replacement
#print axioms Reed.path_unique
#print axioms Reed.path_counts
#print axioms Reed.Reserve.total_weight
#print axioms Reed.Reserve.cost_as_sum
#print axioms Reed.Reserve.bad_score
#print axioms Reed.Reserve.paper_probability
