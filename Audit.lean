module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper

@[expose] public section

/- Check the transitive axiom set of each named theorem, including upstream proofs. -/

-- Conjectures/SampleCompression/RankTwoIntervalPriority/Domains.lean
#print axioms PairBasis.Separated.symm
#print axioms PairBasis.Glued.down
#print axioms PairBasis.mem_avoid
#print axioms PairBasis.avoid_union
#print axioms PairBasis.Interface.step
#print axioms PairBasis.Glued.reattach
#print axioms PairBasis.Cone.extend
#print axioms PairBasis.Glued.outside
#print axioms PairBasis.Hereditary.without
#print axioms PairBasis.Cone.smaller
#print axioms PairBasis.Cone.attach
#print axioms PairBasis.Glued.slice
#print axioms PairBasis.Glued.peels
#print axioms PairBasis.SectionPeels.glue

-- Conjectures/SampleCompression/RankTwoIntervalPriority/Obstruction.lean
#print axioms PairBasis.Cone.restore
#print axioms PairBasis.Cone.newCell
#print axioms PairBasis.Single.extend
#print axioms PairBasis.Single.simplex
#print axioms PairBasis.Glued.closed
#print axioms PairBasis.Glued.rooted
#print axioms PairBasis.Glued.single
#print axioms PairBasis.Glued.rootAt
#print axioms PairBasis.Cone.edge
#print axioms PairBasis.Cone.attachSmall
#print axioms PairBasis.Ranks.free
#print axioms PairBasis.Ranks.restrict
#print axioms PairBasis.First.size
#print axioms PairBasis.Single.glued
#print axioms PairBasis.Universal.without
#print axioms PairBasis.Universal.glued

-- Conjectures/SampleCompression/RankTwoIntervalPriority/Priorities.lean
#print axioms PairBasis.avoid_two
#print axioms PairBasis.joined_small
#print axioms PairBasis.Glued.cut
#print axioms PairBasis.Stable.restrict
#print axioms PairBasis.First.extend
#print axioms PairBasis.First.combine
#print axioms PairBasis.Intervals.cut
#print axioms PairBasis.ranks_step
#print axioms PairBasis.Stable.intervals
#print axioms PairBasis.Glued.findActive
#print axioms PairBasis.Intervals.priority

-- Conjectures/SampleCompression/RankTwoIntervalPriority.lean
#print axioms PairBasis.Rule.intervals
#print axioms PairBasis.Intervals.rule
#print axioms PairBasis.Glued.relative
#print axioms PairBasis.Relative.full
#print axioms PairBasis.Full.peels
#print axioms PairBasis.classification
#print axioms Conjectures.SampleCompression.RankTwoIntervalPriority

-- Paper/Consequences.lean
#print axioms IntervalPriorityApplication.basis_exists
#print axioms IntervalPriorityApplication.nondegenerate_iff
#print axioms IntervalPriorityApplication.fibre
#print axioms IntervalPriorityApplication.lp_value
#print axioms IntervalPriorityApplication.ordered

-- Paper/Cubes.lean
#print axioms IntervalPriorityApplication.cut_by_restriction
#print axioms IntervalPriorityApplication.cube_laws
#print axioms IntervalPriorityApplication.first_block
#print axioms IntervalPriorityApplication.ranks_iff_acyclic

-- Paper/Intervals.lean
#print axioms IntervalPriorityApplication.rule_iff
#print axioms IntervalPriorityApplication.classification

-- Paper/Sharp.lean
#print axioms ThreePoints.laws
#print axioms ThreePoints.unique
#print axioms ThreePoints.cycle
#print axioms ThreePoints.boundary_cycle
#print axioms ThreePoints.no_priority
#print axioms ThreePoints.boundary

-- Paper/Shelling.lean
#print axioms IntervalPriorityApplication.reverse_inclusion
#print axioms IntervalPriorityApplication.reverse_twice
#print axioms IntervalPriorityApplication.prescribed

-- Paper/Violators.lean
#print axioms IntervalPriorityApplication.row
#print axioms IntervalPriorityApplication.potential
#print axioms IntervalPriorityApplication.acyclic
