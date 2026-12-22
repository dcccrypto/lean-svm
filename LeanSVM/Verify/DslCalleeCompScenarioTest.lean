import LeanSVM.Verify.DslCalleeCompTest

/-! Leaf execution gate for `DslCalleeCompTest.runTwoProgAndCommittedScenario`, kept off the
critical chain `DslCalleeCompTest -> DslCalleeCompRejectTest -> ... -> DslCalleeCompRouterSpec`. -/

#guard LeanSVM.Verify.DslCalleeCompTest.runTwoProgAndCommittedScenario
