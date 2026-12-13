import FrontierResearch.Origins
import FrontierResearch.Controls
import FrontierResearch.ChurchRosser
import FrontierResearch.Nonlinear
import FrontierResearch.Traces
import FrontierResearch.Colors
import FrontierResearch.WeakOpen
import FrontierResearch.ReadyBound
import FrontierResearch.CommonName
import FrontierResearch.Shift
import FrontierResearch.Disjoin
import FrontierResearch.Collisions

#print axioms FrontierResearch.compare_iff
#print axioms FrontierResearch.invariant
#print axioms FrontierResearch.represents
#print axioms FrontierResearch.Val.token_law
#print axioms FrontierResearch.Lambda.unary_join
#print axioms FrontierResearch.Lambda.unary_sound
#print axioms FrontierResearch.Lambda.join_code
#print axioms FrontierResearch.Lambda.eta_example
#print axioms FrontierResearch.Lambda.erase_example
#print axioms FrontierResearch.Lambda.lark_example
#print axioms FrontierResearch.Lambda.partial_example
#print axioms FrontierResearch.Controls.loop
#print axioms FrontierResearch.Controls.growth
#print axioms FrontierResearch.Controls.copied
#print axioms FrontierResearch.Controls.distinct
#print axioms FrontierResearch.Controls.distinctAtoms
#print axioms FrontierResearch.Origins.origin
#print axioms FrontierResearch.Origins.one_label
#print axioms FrontierResearch.Origins.weak_separation
#print axioms FrontierResearch.Origins.classify
#print axioms FrontierResearch.Origins.unique_nf
#print axioms FrontierResearch.Origins.Stack.normal
#print axioms FrontierResearch.Substitution.lift_lift
#print axioms FrontierResearch.Substitution.cancel
#print axioms FrontierResearch.Substitution.subst_subst
#print axioms FrontierResearch.ChurchRosser.Red.substituting
#print axioms FrontierResearch.ChurchRosser.lower
#print axioms FrontierResearch.ChurchRosser.eta_body
#print axioms FrontierResearch.ChurchRosser.diamond
#print axioms FrontierResearch.ChurchRosser.confluence
#print axioms FrontierResearch.ChurchRosser.convert_iff_join
#print axioms FrontierResearch.ChurchRosser.mixed_iff_join
#print axioms FrontierResearch.ChurchRosser.unary_equal
#print axioms FrontierResearch.Nonlinear.Rich.substituting
#print axioms FrontierResearch.Nonlinear.Safe.substituting
#print axioms FrontierResearch.Nonlinear.Rich.eta
#print axioms FrontierResearch.Nonlinear.preserve
#print axioms FrontierResearch.Nonlinear.Safe.steps
#print axioms FrontierResearch.Nonlinear.not_identity
#print axioms FrontierResearch.Nonlinear.Stack.reduce
#print axioms FrontierResearch.Nonlinear.stack_excludes_identity
#print axioms FrontierResearch.Nonlinear.inhabited_stack
#print axioms FrontierResearch.Nonlinear.double_example
#print axioms FrontierResearch.Nonlinear.dropping_example
#print axioms FrontierResearch.Head.closed_term
#print axioms FrontierResearch.Head.Move.deterministic
#print axioms FrontierResearch.Head.Move.steps
#print axioms FrontierResearch.Head.J.unprobe
#print axioms FrontierResearch.Head.J.sound
#print axioms FrontierResearch.Traces.Trace.sub
#print axioms FrontierResearch.Traces.Trace.preserve
#print axioms FrontierResearch.Traces.initial
#print axioms FrontierResearch.Traces.merge
#print axioms FrontierResearch.Traces.complete
#print axioms FrontierResearch.Traces.open_iff
#print axioms FrontierResearch.Traces.mixed_iff
#print axioms FrontierResearch.Traces.Blocks.excludes
#print axioms FrontierResearch.Traces.blocked_iff
#print axioms FrontierResearch.Traces.eta_control
#print axioms FrontierResearch.Traces.erase_control
#print axioms FrontierResearch.Traces.duplicate_control
#print axioms FrontierResearch.Traces.binary_negative
#print axioms FrontierResearch.Traces.grow
#print axioms FrontierResearch.Traces.growing_negative
#print axioms FrontierResearch.Colors.unequal
#print axioms FrontierResearch.Colors.has_blocker
#print axioms FrontierResearch.Colors.raise_pair
#print axioms FrontierResearch.Colors.all_distances
#print axioms FrontierResearch.Colors.no_finite_colors
#print axioms FrontierResearch.WeakOpen.Parallel.triangle
#print axioms FrontierResearch.WeakOpen.Parallel.path
#print axioms FrontierResearch.WeakOpen.confluence
#print axioms FrontierResearch.ReadyBound.Small.after
#print axioms FrontierResearch.ReadyBound.no_terminal
#print axioms FrontierResearch.ReadyBound.Good.step
#print axioms FrontierResearch.ReadyBound.reflect_terminal
#print axioms FrontierResearch.ReadyBound.Good.renamed
#print axioms FrontierResearch.ReadyBound.Reach.move
#print axioms FrontierResearch.ReadyBound.Reach.probe
#print axioms FrontierResearch.ReadyBound.Reach.good
#print axioms FrontierResearch.ReadyBound.ready_small
#print axioms FrontierResearch.ReadyBound.keeps_one
#print axioms FrontierResearch.ReadyBound.two_names
#print axioms FrontierResearch.ReadyBound.impossible_partial
#print axioms FrontierResearch.CommonName.loose_step
#print axioms FrontierResearch.CommonName.loose_ready
#print axioms FrontierResearch.CommonName.Can.after
#print axioms FrontierResearch.CommonName.Joint.after
#print axioms FrontierResearch.CommonName.Joint.renamed
#print axioms FrontierResearch.CommonName.Joint.append
#print axioms FrontierResearch.CommonName.joint
#print axioms FrontierResearch.CommonName.common
#print axioms FrontierResearch.CommonName.example_reached
#print axioms FrontierResearch.CommonName.before_choice
#print axioms FrontierResearch.CommonName.after_choice
#print axioms FrontierResearch.Shift.tag_iff
#print axioms FrontierResearch.Shift.not_ident
#print axioms FrontierResearch.Shift.Tree.move
#print axioms FrontierResearch.Shift.tag_tree
#print axioms FrontierResearch.Shift.read_equal
#print axioms FrontierResearch.Shift.Outer.step
#print axioms FrontierResearch.Shift.aligned
#print axioms FrontierResearch.Disjoin.row_tree
#print axioms FrontierResearch.Disjoin.necessary
#print axioms FrontierResearch.Disjoin.one_shift
#print axioms FrontierResearch.Disjoin.sufficient
#print axioms FrontierResearch.Disjoin.collision
#print axioms FrontierResearch.Disjoin.gate
#print axioms FrontierResearch.Disjoin.open_gate
#print axioms FrontierResearch.Disjoin.mixed_gate
#print axioms FrontierResearch.Disjoin.eta_control
#print axioms FrontierResearch.Disjoin.no_control
#print axioms FrontierResearch.Collisions.substitution
#print axioms FrontierResearch.Collisions.renamed_iff
#print axioms FrontierResearch.Collisions.unequal
#print axioms FrontierResearch.Collisions.repeat_in
#print axioms FrontierResearch.Collisions.no_terminal_head
#print axioms FrontierResearch.Collisions.plain_compile
#print axioms FrontierResearch.Collisions.Plain.passive
#print axioms FrontierResearch.Collisions.bounded
#print axioms FrontierResearch.Collisions.no_fixed_range
