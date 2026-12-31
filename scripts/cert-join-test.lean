/- Writes a Lean file that joins the parts of a 1000-element list the way `CertDump` joins those of a long
   function's blocks, both joins. `check-certify-kernel.sh` checks the file: the joins must not make the
   elaborator or the kernel recurse once per element (lean-svm#173). -/
import LeanSVM.Compiler.CertDump

open LeanSVM.Compiler.CertDump

def main : IO Unit := do
  let count := 1000
  let size := 4
  let ranges := (Array.range (count / size)).map fun k => (k * size, size)
  let part (k : Nat) := ((List.range count).drop (k * size)).take size
  IO.println "import LeanSVM.Compiler.CertChunk\nset_option autoImplicit false\n"
  IO.println "-- As opaque to the elaborator as the blocks of a certificate, which the generator has not written out."
  IO.println s!"@[irreducible] def xs : List Nat := List.range {count}\n"
  for h : k in [0:ranges.size] do
    let (start, len) := ranges[k]
    IO.println s!"theorem some_{k} : ((xs.drop {start}).take {len}).filterMap some = {part k} := by decide +kernel"
    IO.println s!"theorem all_{k} : ((xs.drop {start}).take {len}).all (fun _ => true) = true := by decide +kernel"
  IO.println s!"theorem someRest : (xs.drop {count}).filterMap some = [] := by decide +kernel"
  IO.println s!"theorem allRest : (xs.drop {count}).all (fun _ => true) = true := by decide +kernel\n"
  IO.println (renderFilterMapAll "someAll" "xs" "some" (List.range count) ranges (s!"some_{·}") "someRest")
  IO.println s!"theorem allAll : xs.all (fun _ => true) = true :=\n  \
    {renderJoined "all_take_add" "all_drop_step" ranges (s!"all_{·}") "allRest"}"
