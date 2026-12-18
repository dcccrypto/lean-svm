import Examples.StrictFallibleReplay.Base
import Examples.StrictFallibleReplay.Evil
import Examples.StrictFallibleReplay.Packed
import Examples.StrictFallibleReplay.PackedFallible
import Examples.StrictFallibleReplay.Rejections

-- The fixtures and checks live in `Examples/StrictFallibleReplay/*.lean` (same namespace and theorem
-- names as before); this module re-exports them and keeps the namespace hygiene audit.

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.StrictFallibleReplay."
